-- Prove2me | Theorems.hex_bb.hex_95.Thm_RainsStrongConverse_theorem_8
-- name    : RainsStrongConverse.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:18.79219+00:00
-- url     : https://prove2.me/theorems/bb95124e-7129-5754-b1d6-5521933dd9fe
-- title:
--   Theorem 8 — $Q^\dagger_{pp}(\mathcal N)\le\inf_{\ell}\frac1\ell R(\mathcal N^{\otimes\ell})$, with exponentially decaying fidelity above this rate
-- statement:
--   For every quantum channel $\mathcal N$,
--   $$Q^\dagger_{pp}(\mathcal N)\ \le\ \inf_{\ell\in\mathbb N}\frac1\ell R(\mathcal N^{\otimes\ell}).$$
--   Moreover, every sequence $(\mathcal C_n)_n$ of CPPP assisted EG codes for $\mathcal N^{\otimes n}$ whose rate $\liminf_n\frac1n\log|\mathcal C_n|$ exceeds $\inf_{\ell}\frac1\ell R(\mathcal N^{\otimes\ell})$ has exponentially vanishing fidelity:
--   $$\liminf_{n\to\infty}\Big(-\frac1n\log F(\mathcal C_n,\mathcal N^{\otimes n})\Big)>0 .$$
--
--   Differences from the source:
--   - generalization: the capacity bound Q†pp(N) ≤ inf_ℓ R(N^{⊗ℓ})/ℓ → that bound together with the exponential decay of the fidelity, liminf −(1/n) log F > 0, for every CPPP code sequence of rate above the infimum; reason: the decay is the last display (80) of the printed proof and the abstract’s claim; dropping it gives the printed statement
--   - encoding: inf over ℓ ∈ ℕ (ℕ = {1, 2, …}) → ⨅ over ℓ : ℕ with 1 ≤ ℓ of (1/ℓ) · R(N^{⊗ℓ}) in EReal; reason: the paper indexes from 1; same instances
--   - encoding: code sequences {C_n}_{n∈ℕ}, ℕ = {1, 2, …} → code sequences indexed by all n ∈ ℕ including 0; reason: the n = 0 term never affects a liminf or a limit; same rates and conclusions
--   - encoding: −(1/n) log F(C_n, N^{⊗n}) → (1/n) · negLog2 F in EReal, with −log 0 = +∞; reason: Lean convention; Real.logb 2 0 = 0 would be a junk value; same instances
--   - reading: LOCC operations, defined only by citation of [37], [38] → finite-round LOCC: the closure of one-way rounds (finite instrument on one side, conditioned channel on the other) under composition; reason: the paper gives no definition; this is the standard finite-round class of [37], [38]
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
--   - encoding: sup over finite reference systems R (pure φ_RA for I_c, states ρ_RA otherwise) → sup over R = ℂ^k, k ∈ ℕ; reason: every finite system is some ℂ^k up to relabelling, which changes no entropy or divergence value; same instances
--   - encoding: auxiliary systems Ã, B̃ of arbitrary dimension chosen by the code → Ã = ℂ^{ta}, B̃ = ℂ^{tb} with ta, tb ∈ ℕ chosen by the code; reason: every finite system is some ℂ^k up to relabelling; same codes
--   - encoding: a fixed maximally entangled state Φ of Schmidt rank M → the standard-basis vector M^{-1/2} Σ_x |x⟩|x⟩; reason: any fixed choice differs by a local unitary, which an LO or LOCC decoder absorbs; same capacities
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Theorem 8, p. 8

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Theorem 8 (p. 8): for every channel `N`,
`Q†_pp(N) ≤ inf_{ℓ ∈ ℕ} (1/ℓ) R(N^{⊗ℓ})`; moreover (proof, (80), and abstract) every sequence of
CPPP assisted EG codes whose rate exceeds this infimum has fidelity decaying exponentially:
`liminf_n (−(1/n) log F(C_n, N^{⊗n})) > 0`. -/
theorem theorem_8 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (N : QMap a b) (hN : IsCPTP N) :
    Qdagpp N ≤ (⨅ (ℓ : ℕ) (_ : 1 ≤ ℓ), (((1 : ℝ) / ℓ : ℝ) : EReal) * rainsInfo (tensorPow N ℓ)) ∧
      ∀ C : CodeSeq a b, (∀ n, (C n).Admissible .cppp) →
        (⨅ (ℓ : ℕ) (_ : 1 ≤ ℓ), (((1 : ℝ) / ℓ : ℝ) : EReal) * rainsInfo (tensorPow N ℓ)) < codeRate C →
        0 < liminf (fun n : ℕ => (((1 : ℝ) / n : ℝ) : EReal) * negLog2 (fidSeq C N n)) atTop := by sorry

end RainsStrongConverse
