-- Prove2me | Theorems.hex_cf.hex_ad.Thm_BulkSpectralGap_theorem_3_1
-- name    : BulkSpectralGap.theorem_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:49:04.5409+00:00
-- url     : https://prove2.me/theorems/cfad904f-2325-5a88-8bcd-13f03f94d94e
-- title:
--   Theorem 3.1 — undecidability of the bulk spectral gap
-- statement:
--   Fix a universal Turing machine $M$. There is a computable map $m\mapsto F(m)$ from inputs $m\in\mathbb N$ to translation-invariant nearest-neighbour chains on $\mathbb Z$ with fixed local dimension, uniformly bounded local terms and algebraic matrix entries, such that each $F(m)$ has a KMS ground state and:
--
--   1. if $M(m)$ does not halt, some KMS ground state has a locally non-degenerate bulk gap of at least $4$;
--   2. if $M(m)$ halts, the system is strongly bulk-gapless, and $\operatorname{Spec}(H_\omega)=[0,\infty)$ for every KMS ground state $\omega$.
--
--   Consequently
--   $$M(m)\text{ halts}\Rightarrow\Delta_{\mathrm{bulk}}(F(m))=0,\qquad M(m)\text{ does not halt}\Rightarrow\Delta_{\mathrm{bulk}}(F(m))\ge1.\tag{S54}$$
--   Deciding whether $\Delta_{\mathrm{bulk}}>0$ is undecidable, even under the promise that either $\Delta_{\mathrm{bulk}}\ge1$ or the system is strongly bulk-gapless with $\operatorname{Spec}(H_\omega)=[0,\infty)$ for every KMS ground state. In particular, no algorithm, given the local interaction matrices, produces rational lower bounds $\ell_s$, $s\in\mathbb N$, with
--   $$\ell_s\le\Delta_{\mathrm{bulk}}\ \text{for every }s,\qquad\lim_{s\to\infty}\ell_s=\Delta_{\mathrm{bulk}}.\tag{S55}$$
--
--   Together with Theorem 2.5, which certifies the bulk gap from above, this shows that the bulk gap is uncomputable from below.
--
--   Differences from the source:
--   - encoding: local interaction matrices with exactly encoded algebraic entries; algorithms; a fixed universal Turing machine $M$ → codes `Inst` (local dimension and, for every entry, an integer polynomial with an isolating rational box), `Computable`/`Partrec` maps on codes, a universal partial recursive code `u` with `Halts u m` for “$M(m)$ halts”; reason: a standard exact encoding; every valid code denotes Hermitian matrices with algebraic entries and every such pair of matrices has a code
--   - encoding: $\|h\|\le C$ → $-C\le h\le C$ (`OpNormLE`); reason: equivalent for Hermitian $h$
--   - encoding: states $\omega$ of the quasi-local algebra $\mathcal A$; conditions for all $a$ in the domain of $\delta_F$ → consistent families of normalized positive linear functionals on the local algebras $\mathcal A_S$; conditions for all $a\in\mathcal A_{\mathrm{loc}}$; reason: a state of $\mathcal A$ is determined by and extends uniquely from its restriction to $\mathcal A_{\mathrm{loc}}$, and $\mathcal A_{\mathrm{loc}}$ is a core for $\delta_F$ (p. 13)
--   - encoding: the GNS representation $(\mathcal H_\omega,\pi_\omega,\Omega_\omega)$ and $H_\omega$ of Proposition 1.4 → every GNS triple of $\omega$, and $H_\omega$ := the closure of $\pi(a)\Omega\mapsto -i\pi(\delta_F(a))\Omega$ on $\pi(\mathcal A_{\mathrm{loc}})\Omega$; reason: GNS triples are unitarily equivalent and the spectral conditions are invariant; for a KMS ground state this closure is the positive self-adjoint operator of Eq. (S10), for which $\pi(\mathcal A_{\mathrm{loc}})\Omega$ is a core
--   - encoding: $\Delta_{\mathrm{bulk}}=\sup\{\gamma\ge0\mid G_\gamma\ne\emptyset\}$ as a number → a value in $[0,\infty]$; reason: Lean convention; the supremum of an unbounded set is $\infty$ instead of a junk value
--   - generalization: (S55): no algorithm producing such lower bounds (for all instances) → no computable $\ell$ that satisfies (S55) on every instance in the promise set; reason: an algorithm correct on all instances is correct on the promise set, so this implies the paper's clause
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Theorem 3.1, pp. 24-25 (proof pp. 34-35)

import Mathlib
import Definitions.hex_45.hex_79.Def_BulkSpectralGap_Instances

open Filter Topology
open scoped ENNReal

namespace BulkSpectralGap

/-- **Theorem 3.1** (arXiv:2606.03836v5, pp. 24–25; undecidability of the bulk spectral gap).
For a fixed universal Turing machine `M = u`, there is a computable map `m ↦ F(m)` to exactly
encoded translation-invariant nearest-neighbour chains on `ℤ` with fixed local dimension
`q`, uniformly bounded local terms (`‖h₁‖, ‖h₂‖ ≤ C`) and algebraic entries, such that every
`F(m)` has a KMS ground state and
* (i) if `M(m)` does not halt, some KMS ground state has a locally non-degenerate bulk gap of at
  least `4`;
* (ii) if `M(m)` halts, the system is strongly bulk-gapless and `Spec(H_ω) = [0, ∞)` for every
  KMS ground state `ω`;
* (S54) `M(m)` halts ⇒ `Δ_bulk(F(m)) = 0`, and `M(m)` does not halt ⇒ `Δ_bulk(F(m)) ≥ 1`.

Consequently no algorithm decides `Δ_bulk > 0` on the instances promised to satisfy `Δ_bulk ≥ 1`
or to be strongly bulk-gapless with `Spec(H_ω) = [0, ∞)` for every KMS ground state, and no
algorithm produces rational lower bounds `ℓ_s ≤ Δ_bulk` with `ℓ_s → Δ_bulk` (Eq. (S55)), even if
it only has to be correct on the promised instances. -/
theorem theorem_3_1 (u : Nat.Partrec.Code) (hu : IsUniversal u) :
    ∃ (q : ℕ) (C : ℝ) (F : ℕ → Inst), Computable F ∧
      (∀ m, (F m).IsValid ∧ (F m).dim = q ∧ OpNormLE (F m).h₁ C ∧ OpNormLE (F m).h₂ C) ∧
      (∀ m, ∃ ω, (F m).dyn.IsKMSGroundState ω) ∧
      (∀ m, ¬ Halts u m →
        ∃ ω, (F m).dyn.IsKMSGroundState ω ∧ HasLocNondegGap (F m).dyn ω 4) ∧
      (∀ m, Halts u m →
        IsStronglyBulkGapless (F m).dyn ∧
          ∀ ω, (F m).dyn.IsKMSGroundState ω → SpecIsHalfLine (F m).dyn ω) ∧
      (∀ m, (Halts u m → (F m).bulkGap = 0) ∧ (¬ Halts u m → 1 ≤ (F m).bulkGap)) ∧
      (¬ ∃ dec : Inst → Bool, Computable dec ∧
        ∀ x : Inst, x.InPromise → (dec x = true ↔ 0 < x.bulkGap)) ∧
      (¬ ∃ ℓ : Inst → ℕ → RatCode, Computable₂ ℓ ∧
        ∀ x : Inst, x.InPromise →
          (∀ s, (((ℓ x s).val : ℝ) : EReal) ≤ (x.bulkGap : EReal)) ∧
          Tendsto (fun s => (((ℓ x s).val : ℝ) : EReal)) atTop (𝓝 (x.bulkGap : EReal))) := by sorry

end BulkSpectralGap
