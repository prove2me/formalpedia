-- Prove2me | Theorems.hex_73.hex_6d.Thm_BulkSpectralGap_corollary_3_2
-- name    : BulkSpectralGap.corollary_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:49:03.630014+00:00
-- url     : https://prove2.me/theorems/736d8586-4f0b-55da-91e9-ad7cffad071c
-- title:
--   Corollary 3.2 — the bulk-gaplessness promise problem is RE-complete
-- statement:
--   Consider translation-invariant nearest-neighbour chains on $\mathbb Z$ given by local interaction matrices with exactly encoded algebraic entries.
--
--   1. The promise problem $\Delta_{\mathrm{bulk}}=0$ (yes) versus $\Delta_{\mathrm{bulk}}\ge1$ (no) is in RE: some partial recursive procedure halts on every yes-instance and on no no-instance.
--   2. It is RE-hard, already for fixed local dimension and uniformly bounded local terms, and even when the yes-instances are required to satisfy $\operatorname{Spec}(H_\omega)=[0,\infty)$ for every KMS ground state $\omega$: for a universal machine there is a computable many-one reduction of the halting problem.
--   3. Equivalently, exchanging yes and no gives a coRE-complete problem.
--   4. No algorithm produces convergent rational lower bounds on $\Delta_{\mathrm{bulk}}$, and no algorithm producing convergent rational upper bounds $u_j\searrow\Delta_{\mathrm{bulk}}$ has a computable convergence rate $N(k)$ with $u_{N(k)}\le\Delta_{\mathrm{bulk}}+2^{-k}$, including the bounds of the hierarchy.
--
--   Differences from the source:
--   - encoding: local interaction matrices with exactly encoded algebraic entries; algorithms; a fixed universal Turing machine $M$ → codes `Inst` (local dimension and, for every entry, an integer polynomial with an isolating rational box), `Computable`/`Partrec` maps on codes, a universal partial recursive code `u` with `Halts u m` for “$M(m)$ halts”; reason: a standard exact encoding; every valid code denotes Hermitian matrices with algebraic entries and every such pair of matrices has a code
--   - encoding: $\|h\|\le C$ → $-C\le h\le C$ (`OpNormLE`); reason: equivalent for Hermitian $h$
--   - encoding: states $\omega$ of the quasi-local algebra $\mathcal A$; conditions for all $a$ in the domain of $\delta_F$ → consistent families of normalized positive linear functionals on the local algebras $\mathcal A_S$; conditions for all $a\in\mathcal A_{\mathrm{loc}}$; reason: a state of $\mathcal A$ is determined by and extends uniquely from its restriction to $\mathcal A_{\mathrm{loc}}$, and $\mathcal A_{\mathrm{loc}}$ is a core for $\delta_F$ (p. 13)
--   - encoding: the GNS representation $(\mathcal H_\omega,\pi_\omega,\Omega_\omega)$ and $H_\omega$ of Proposition 1.4 → every GNS triple of $\omega$, and $H_\omega$ := the closure of $\pi(a)\Omega\mapsto -i\pi(\delta_F(a))\Omega$ on $\pi(\mathcal A_{\mathrm{loc}})\Omega$; reason: GNS triples are unitarily equivalent and the spectral conditions are invariant; for a KMS ground state this closure is the positive self-adjoint operator of Eq. (S10), for which $\pi(\mathcal A_{\mathrm{loc}})\Omega$ is a core
--   - encoding: $\Delta_{\mathrm{bulk}}=\sup\{\gamma\ge0\mid G_\gamma\ne\emptyset\}$ as a number → a value in $[0,\infty]$; reason: Lean convention; the supremum of an unbounded set is $\infty$ instead of a junk value
--   - reading: no computable convergence rate for convergent upper bounds on $\Delta_{\mathrm{bulk}}$ (all instances) → the algorithm need only be correct on valid instances with $\Delta_{\mathrm{bulk}}<\infty$; reason: a rational upper bound on $\Delta_{\mathrm{bulk}}=\infty$ cannot exist, so the clause is about finite gaps; requiring less of the algorithm makes the impossibility stronger
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Corollary 3.2, p. 25 (proof p. 25)

import Mathlib
import Definitions.hex_45.hex_79.Def_BulkSpectralGap_Instances

open Filter Topology
open scoped ENNReal

namespace BulkSpectralGap

/-- **Corollary 3.2** (arXiv:2606.03836v5, p. 25; computability and RE-completeness of the bulk
spectral gap). For translation-invariant nearest-neighbour chains on `ℤ` given by exactly encoded
algebraic interaction matrices:
* (a) the promise problem `Δ_bulk = 0` (yes) versus `Δ_bulk ≥ 1` (no) is in RE: a partial
  recursive procedure halts on every yes-instance and on no no-instance;
* (b) it is RE-hard already for fixed local dimension and uniformly bounded terms, with every
  halting (yes) instance satisfying `Spec(H_ω) = [0, ∞)` for every KMS ground state: for a
  universal machine `u` there is a computable many-one reduction of halting;
* (c) equivalently, exchanging yes and no gives a coRE-complete problem;
* (d) no algorithm produces convergent rational lower bounds on `Δ_bulk`, and no algorithm
  produces convergent rational upper bounds together with a computable convergence rate. -/
theorem corollary_3_2 :
    -- (a) RE membership
    (∃ p : Inst →. ℕ, Partrec p ∧
      ∀ x : Inst, x.IsValid → (x.bulkGap = 0 → (p x).Dom) ∧ (1 ≤ x.bulkGap → ¬ (p x).Dom)) ∧
    -- (b) RE-hardness, fixed local dimension, bounded terms, `Spec(H_ω) = [0,∞)` on yes-instances
    (∀ u : Nat.Partrec.Code, IsUniversal u →
      ∃ (q : ℕ) (C : ℝ) (f : ℕ → Inst), Computable f ∧
        ∀ m, (f m).IsValid ∧ (f m).dim = q ∧ OpNormLE (f m).h₁ C ∧ OpNormLE (f m).h₂ C ∧
          (Halts u m → (f m).bulkGap = 0 ∧
            ∀ ω, (f m).dyn.IsKMSGroundState ω → SpecIsHalfLine (f m).dyn ω) ∧
          (¬ Halts u m → 1 ≤ (f m).bulkGap)) ∧
    -- (c) the exchanged problem `Δ_bulk ≥ 1` (yes) versus `Δ_bulk = 0` (no) is coRE-complete
    ((∃ p : Inst →. ℕ, Partrec p ∧
      ∀ x : Inst, x.IsValid → (x.bulkGap = 0 → (p x).Dom) ∧ (1 ≤ x.bulkGap → ¬ (p x).Dom)) ∧
     ∀ u : Nat.Partrec.Code, IsUniversal u →
      ∃ (q : ℕ) (C : ℝ) (f : ℕ → Inst), Computable f ∧
        ∀ m, (f m).IsValid ∧ (f m).dim = q ∧ OpNormLE (f m).h₁ C ∧ OpNormLE (f m).h₂ C ∧
          (¬ Halts u m → 1 ≤ (f m).bulkGap) ∧ (Halts u m → (f m).bulkGap = 0)) ∧
    -- (d) no convergent lower bounds
    (¬ ∃ ℓ : Inst → ℕ → RatCode, Computable₂ ℓ ∧
      ∀ x : Inst, x.IsValid →
        (∀ s, (((ℓ x s).val : ℝ) : EReal) ≤ (x.bulkGap : EReal)) ∧
        Tendsto (fun s => (((ℓ x s).val : ℝ) : EReal)) atTop (𝓝 (x.bulkGap : EReal))) ∧
    -- (d) no computable convergence rate for convergent upper bounds
    (¬ ∃ (υ : Inst → ℕ → RatCode) (N : Inst → ℕ → ℕ), Computable₂ υ ∧ Computable₂ N ∧
      ∀ x : Inst, x.IsValid → x.bulkGap ≠ ⊤ →
        (∀ j, (x.bulkGap : EReal) ≤ (((υ x j).val : ℝ) : EReal)) ∧
        Tendsto (fun j => (((υ x j).val : ℝ) : EReal)) atTop (𝓝 (x.bulkGap : EReal)) ∧
        ∀ k, (((υ x (N x k)).val : ℝ) : EReal) ≤ (x.bulkGap : EReal) + (((2 : ℝ) ^ k)⁻¹ : ℝ)) := by sorry

end BulkSpectralGap
