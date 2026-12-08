-- Prove2me | Theorems.hex_9a.hex_04.Thm_WitnessExpansion_lemma_11
-- name    : WitnessExpansion.lemma_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:55:31.842713+00:00
-- url     : https://prove2.me/theorems/9a04657c-4b1c-5907-ae8b-dfe37570e25a
-- title:
--   Lemma 11 — sector data of $P_n$
-- statement:
--   For $n=4m+r\ge4$ ($m\ge1$, $r\in\{0,1,2,3\}$): $\sum_\ell B_\ell(P_n)z^\ell=P_r[z]P[z]^{m-1}$ and $\sum T_{\ell_1,\ell_2,\ell_3}(P_n)x^{\ell_1}y^{\ell_2}z^{\ell_3}=T_r[x,y,z]T[x,y,z]^{m-1}$ (F101).
--
--   Differences from the source:
--   - encoding: Majorana indices 1, …, 2n; n modes as n qubits → Fin (2n) (0-based) with the published FermiCap.Gaussian.majorana; basis Fin n → Fin 2; reason: index shift and relabelling
--   - encoding: generating functions Σ B_ℓ z^ℓ and Σ T_{ℓ1ℓ2ℓ3} x^{ℓ1}y^{ℓ2}z^{ℓ3} → genB n A : ℝ[X] (ℓ ≤ n) and genT n A : MvPolynomial (Fin 3) ℂ over ℓ1+ℓ2+ℓ3 ≤ n; reason: the polynomial identities are the coefficientwise statements; T is complex-valued by (F39)
--   - encoding: P_n, |η_r⟩⟨η_r|, P_4^{⊗m} (87)-(88), (F17)-(F18) → seedProj n; reason: seedProj (4+r) = |η_r⟩⟨η_r| and seedProj (4m) = P_4^{⊗m} by construction
-- source:
--   arXiv:2606.27105v1, Lemma 11, p. 65

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian


/-- **Lemma 11** (function for `P_n`), arXiv:2606.27105v1, p. 65. For `n = 4m + r ≥ 4`
(`m ≥ 1`, `r ∈ {0,1,2,3}`), `Σ_ℓ B_ℓ(P_n)z^ℓ = P_r[z]P[z]^{m−1}` and
`Σ T_{ℓ₁,ℓ₂,ℓ₃}(P_n)x^{ℓ₁}y^{ℓ₂}z^{ℓ₃} = T_r[x,y,z]T[x,y,z]^{m−1}` (F101). -/
theorem lemma_11 (n : ℕ) (hn : 4 ≤ n) :
    genB n (seedProj n) = polyPr (n % 4) * polyP ^ (n / 4 - 1) ∧
    genT n (seedProj n) = polyTr (n % 4) * polyT ^ (n / 4 - 1) := by sorry

end WitnessExpansion
