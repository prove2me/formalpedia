-- Prove2me | Theorems.hex_a8.hex_89.Thm_WitnessExpansion_lemma_8
-- name    : WitnessExpansion.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:54:39.718519+00:00
-- url     : https://prove2.me/theorems/a889eb91-5221-5deb-9b51-97d95666ba9b
-- title:
--   Lemma 8 — sector data of $|\mathrm{GHZ}_4\rangle$
-- statement:
--   For $P_4=|\mathrm{GHZ}_4\rangle\langle\mathrm{GHZ}_4|$: $\sum_\ell B_\ell(P_4)z^\ell=P[z]=1+14z^2+z^4$ and $\sum_{\ell_1+\ell_2+\ell_3\le4}T_{\ell_1,\ell_2,\ell_3}(P_4)x^{\ell_1}y^{\ell_2}z^{\ell_3}=T[x,y,z]=1+14(x^2+y^2+z^2+x^2y^2+y^2z^2+z^2x^2)+x^4+y^4+z^4-168xyz$ (F59).
--
--   Differences from the source:
--   - encoding: Majorana indices 1, …, 2n; n modes as n qubits → Fin (2n) (0-based) with the published FermiCap.Gaussian.majorana; basis Fin n → Fin 2; reason: index shift and relabelling
--   - encoding: generating functions Σ B_ℓ z^ℓ and Σ T_{ℓ1ℓ2ℓ3} x^{ℓ1}y^{ℓ2}z^{ℓ3} → genB n A : ℝ[X] (ℓ ≤ n) and genT n A : MvPolynomial (Fin 3) ℂ over ℓ1+ℓ2+ℓ3 ≤ n; reason: the polynomial identities are the coefficientwise statements; T is complex-valued by (F39)
-- source:
--   arXiv:2606.27105v1, Lemma 8, p. 60

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian


/-- **Lemma 8** (function for `GHZ_4`), arXiv:2606.27105v1, p. 60. For `P_4 = |GHZ_4⟩⟨GHZ_4|`,
`Σ_ℓ B_ℓ(P_4)z^ℓ = P[z] = 1 + 14z² + z⁴` and
`Σ_{ℓ₁+ℓ₂+ℓ₃≤4} T_{ℓ₁,ℓ₂,ℓ₃}(P_4)x^{ℓ₁}y^{ℓ₂}z^{ℓ₃} = T[x,y,z]
= 1 + 14(x²+y²+z²+x²y²+y²z²+z²x²) + x⁴ + y⁴ + z⁴ − 168xyz` (F59). -/
theorem lemma_8 :
    genB 4 (proj (ghzVec 4)) = polyP ∧ genT 4 (proj (ghzVec 4)) = polyT := by sorry

end WitnessExpansion
