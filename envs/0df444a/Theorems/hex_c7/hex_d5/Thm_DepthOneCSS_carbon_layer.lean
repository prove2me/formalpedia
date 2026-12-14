-- Prove2me | Theorems.hex_c7.hex_d5.Thm_DepthOneCSS_carbon_layer
-- name    : DepthOneCSS.carbon_layer
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:30.408176+00:00
-- url     : https://prove2.me/theorems/c7d50504-0264-5529-bcaa-1c09bac6d318
-- title:
--   Carbon non-Clifford layer, Eqs. (6) and (8) — the triangle layer equals the seed pair layer on seed bits and implements $\bar S_1\bar S_2\overline{CS}^\dagger_{12}$
-- statement:
--   The layer $\prod S_aCS^\dagger_{ab}CS^\dagger_{ac}CS_{bc}$ over the triangles $\{1,2,12\},\{3,4,11\},\{5,6,10\},\{7,8,9\}$ ($c$ the kernel qubit) multiplies $|x\rangle$ by $i^{\sum(x_a-x_ax_b-x_ax_c+x_bx_c)}$. For bits $x_a,x_b,x_c$ and $s_a=x_a\oplus x_c$, $s_b=x_b\oplus x_c$, the integer identity $s_a-s_as_b=x_a-x_ax_b-x_ax_c+x_bx_c$ holds (Eq. (8)), so the exponent on every basis state equals the exponent of the frozen-cube pair layer evaluated on the seed bits (the parities of the sets $F_i$). The layer preserves the Carbon code and multiplies the codeword with logical bits $(\lambda_1,\lambda_2)$ (frozen-cube basis) by $i^{\lambda_1+\lambda_2-\lambda_1\lambda_2}$, i.e. acts as $\bar S_1\bar S_2\overline{CS}^\dagger_{12}$.
--
--   Differences from the source:
--   - encoding: qubits labelled 1, …, n → index i : Fin n is qubit i + 1 (lab, labSet, qb); reason: Lean convention, no instance changes
--   - encoding: the frozen-cube logical basis on the Carbon code → logicalState carbon (toCarbon ∘ frozenXbar) λ, the X̄ supports placed on qubits 1–8; reason: the frozen cube's logicals remain logicals of the Carbon code (p. 5)
-- source:
--   arXiv:2610.06730v1, Carbon non-Clifford layer, Eqs. (6) and (8) (Section III, PDF 4), p. 4

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_b4.hex_b5.Def_DepthOneCSS_Carbon

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Carbon non-Clifford layer, Eqs. (6) and (8) (Sec. III, pp. 4-5). The layer
`∏ S_a CS†_ab CS†_ac CS_bc` over the triangles `{1,2,12}, {3,4,11}, {5,6,10}, {7,8,9}` multiplies a
basis state by `i^{∑ (x_a − x_a x_b − x_a x_c + x_b x_c)}`; by the integer identity
`s_a − s_a s_b = x_a − x_a x_b − x_a x_c + x_b x_c` with `s_a = x_a ⊕ x_c`, `s_b = x_b ⊕ x_c`
(Eq. (8)) its phase on every computational basis state equals the phase of the seed pair layer
on the seed bits. It preserves the Carbon code and acts on it as `S̄₁ S̄₂ CS̄†₁₂` in the frozen-cube
logical basis (codeword `(λ₁, λ₂)` multiplied by `i^{λ₁ + λ₂ − λ₁λ₂}`). -/
theorem carbon_layer :
    carbonLayer = Matrix.diagonal (fun x => I ^ triangleExponent x) ∧
    (∀ xa xb xc : ZMod 2,
      ((xa + xc).val : ℤ) - (xa + xc).val * (xb + xc).val =
        (xa.val : ℤ) - xa.val * xb.val - xa.val * xc.val + xb.val * xc.val) ∧
    (∀ x : BVec (Fin 12),
      triangleExponent x = pairExponent (parities carbonM fun j => x (finSumFinEquiv j))) ∧
    PreservesCode carbon carbonLayer ∧
    ∀ lam : BVec (Fin 2),
      carbonLayer *ᵥ logicalState carbon (fun j => toCarbon (frozenXbar j)) lam =
        (I ^ (((lam 0).val : ℤ) + (lam 1).val - (lam 0).val * (lam 1).val)) •
          logicalState carbon (fun j => toCarbon (frozenXbar j)) lam := by sorry

end DepthOneCSS
