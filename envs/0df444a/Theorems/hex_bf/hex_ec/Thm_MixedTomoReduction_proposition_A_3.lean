-- Prove2me | Theorems.hex_bf.hex_ec.Thm_MixedTomoReduction_proposition_A_3
-- name    : MixedTomoReduction.proposition_A_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:30.885992+00:00
-- url     : https://prove2.me/theorems/bfec6026-f99e-5dd4-a7ca-4157a6b6e0b7
-- title:
--   $\mathrm{Mix}(\mathcal A_{\mathrm{GPS}})$ implements the PGM over the rank-$r$ Hilbert–Schmidt measure
-- statement:
--   Let $n\ge1$ and $1\le r\le d$. For every input operator $\psi$ on $(\mathbb C^d)^{\otimes n}$ and every $\mu^{d,r}_{\mathrm{HS}}$-measurable set $X\subseteq\mathbb C^{d\times d}$,
--   $$\Pr_{\mathrm{Mix}(\mathcal A_{\mathrm{GPS}})}[\sigma\in X\mid\psi]=\Pr_{\mathrm{PGM}}[\sigma\in X\mid\psi],$$
--   where the left side is $\operatorname{tr}\big(\Phi^{d,r}_{\mathrm{Purify}}(\psi)\cdot\int_{Y}D[n]\,|u\rangle\langle u|^{\otimes n}du\big)$, $Y=\{|u\rangle:\operatorname{tr}_2|u\rangle\langle u|\in X\}$, $D=dr$, and the right side is $\int_X\operatorname{tr}\big(\psi\,M^{d,r}_{\mathrm{HS}}(\sigma)\big)$. Thus $\mathrm{Mix}(\mathcal A_{\mathrm{GPS}})$ implements the pretty good measurement over the rank-$r$ Hilbert–Schmidt measure.
--
--   This describes the algorithm without the purification channel: it is a PGM over the induced measure on rank-$r$ states.
--
--   Differences from the source:
--   - generalization: one fixed Schur transform U_Schur ([BCH05]) with Young's orthogonal basis on Sp_λ and the Gelfand–Tsetlin basis on V^d_λ → every SchurTransform: any unitary with U P(π)Q_d(M) U† = Σ_λ |λ⟩⟨λ| ⊗ κ_λ(π) ⊗ ν_λ(M) for all π and all M, κ_λ Young's orthogonal representation, any orthonormal basis of each V^d_λ indexed by the SSYTs; reason: the proofs use only Schur–Weyl duality and that κ_λ is real orthogonal; the paper's transform is one SchurTransform
--   - reading: no range for r stated in the lemma → 1 ≤ r ≤ d; reason: the standing range of Theorem 1.1 (r ≤ d, rank-r states need r ≥ 1), under which Sections 3 and A work
--   - reading: "for any input ψ"; probabilities Pr[σ ∈ X | ψ] → every operator ψ on (ℂᵈ)^{⊗n}; both sides as the complex trace expressions of p. 44; reason: the paper calls ψ "generic, not necessarily in the symmetric subspace" and both sides are linear in ψ
--   - reading: "any measurable set X ⊆ ℂ^{d×d} (measured with μ^{d,r}_HS)" → every μ^{d,r}_HS-null-measurable set X; reason: the measurable sets of the measure μ^{d,r}_HS (its completion), which include the Borel sets
--   - reading: Φ^{d,r}_Purify on a generic input → the Kraus map (33) conjugated by the Schur transforms (trace-non-increasing on weight with ℓ(λ) > r); reason: the paper's own description of Φ on generic inputs (p. 45)
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 45, Proposition A.3 (definitions pp. 43–44)

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Proposition A.3 (p. 45): `Mix(A_GPS)` implements the pretty good measurement over the rank-`r`
Hilbert–Schmidt measure: `Pr_{Mix(A_GPS)}[σ ∈ X | ψ] = Pr_PGM[σ ∈ X | ψ]`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem proposition_A_3 (d r n : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d) (hn : 1 ≤ n)
    (T₁ : SchurTransform d n) (T₂ : SchurTransform r n) (ψ : Op (Word (Fin d) n))
    (X : Set (Op (Fin d))) (hX : NullMeasurableSet X (hsMeasure d r)) :
    mixProb T₁ T₂ ψ X = pgmProb d r n ψ X := by sorry

end MixedTomoReduction
