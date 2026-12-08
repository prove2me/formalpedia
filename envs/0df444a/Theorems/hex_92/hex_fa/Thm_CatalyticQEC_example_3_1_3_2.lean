-- Prove2me | Theorems.hex_92.hex_fa.Thm_CatalyticQEC_example_3_1_3_2
-- name    : CatalyticQEC.example_3_1_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:50.112334+00:00
-- url     : https://prove2.me/theorems/92fa40e9-b9f8-5f8c-a40c-237350b3fb38
-- title:
--   [[3,1,3;2]] EAQEC code (Sec. 7, pp. 25-26) (corrected: |0̃10⟩ = (|000⟩ − |110⟩)/√2 in (52))
-- statement:
--   For $H_4=\begin{pmatrix}1&1&0\\1&0&1\end{pmatrix}$: (i) $\{a\in\mathbb F_4^3:\langle H_4,a\rangle=0\}$ has dimension 1 and minimum distance 3; (ii) $\gamma(\tilde H_4)$, $\tilde H_4=(\omega H_4;\bar\omega H_4)$, is the matrix (50); (iii) the vectors (51) form a symplectic basis and $\mathrm{span}\{u_1,v_1,u_2,v_2\}=\mathrm{rowspace}(H)$; (iv) $C=\mathrm{rowspace}(H)^\perp$ has dimension 2, $\mathrm{iso}(C^\perp)=0$, parameters $[[3,1;2]]$, every nonzero element of weight $\ge3$ and distance exactly 3 (not $\ge4$); (v) the joint $+1$ eigenspace of $N_{u_1},N_{u_2},N_{u_3}$ is spanned by $|\widetilde{000}\rangle=(|000\rangle+|110\rangle)/\sqrt2$; (vi) $N_{b_1v_1+b_2v_2+b_3v_3}|\widetilde{000}\rangle$ are the states (52) (with $|\widetilde{010}\rangle$ corrected) and $N_{v_1}=X\otimes I\otimes X$, $N_{v_2}=Z\otimes I\otimes Z$, $N_{v_1+v_2}=Y\otimes I\otimes Y$, $N_{v_3}=X\otimes X\otimes X$, $N_{v_1+v_3}=I\otimes X\otimes I$, $N_{v_2+v_3}=Y\otimes X\otimes Y$, $N_{v_1+v_2+v_3}=Z\otimes X\otimes Z$; (vii) $U_\Upsilon=\sum_b|\tilde b\rangle\langle b|$ is the matrix (53); (viii) $(U_\Upsilon\otimes I)|m\rangle|\Phi_+\rangle^{\otimes2}=\tfrac12\sum_{b}|\widetilde{m\,b}\rangle|b\rangle$, $m\in\{0,1\}$, the codewords (54).
--
--   Differences from the source:
--   - correction: (52): |0̃10⟩ = N_{v2}|0̃00⟩ = (Z⊗I⊗Z)|0̃00⟩ = (|101⟩ − |011⟩)/√2 → (|000⟩ − |110⟩)/√2; reason: (Z⊗I⊗Z)(|000⟩ + |110⟩)/√2 = (|000⟩ − |110⟩)/√2; the printed vector equals −|0̃11⟩, so the eight states would not be a basis; the column of (53) for |010⟩ is (1, 0, 0, 0, 0, 0, −1, 0)/√2, the corrected vector (all eight columns of (53) were checked against the corrected (52))
--   - encoding: labels |b̃⟩ = |b_3 b_2 b_1⟩ with |0̃01⟩ = N_{v_1}|0̃00⟩; rows and columns of (53) in binary order → label string x_0x_1x_2 with x_2 = b_1, x_1 = b_2, x_0 = b_3; (53) indexed by the binary value of x_0x_1x_2; in (54) Alice's qubits 2, 3 are paired with Bob's 1, 2; reason: reading of the printed labels fixed by (53) and (54): column 1 of (53) is |0̃01⟩ and |0_L⟩ pairs |0̃01⟩ with |01⟩_B
--   - reading: "a [[3, 1, 3; 2]] EAQEC code" → IsCodeParams 3 1 2 C, every nonzero element of C has weight ≥ 3, and ¬ HasDistance C 4 (distance exactly 3); reason: symplectic-code convention of Sec. 2.4
--   - reading: "the simultaneous +1 eigenstate of the commuting operators N_{u_i}" → the joint +1 eigenspace equals span{|0̃00⟩}; reason: "the" eigenstate: unique up to scalar
--   - encoding: F4 = {0, 1, ω, ω̄} with the tables of pp. 17-18, γ by its table → F4 = GaloisField 2 2, ω a root of x²+x+1, ω̄ = ω², γ(a) = (Tr(ωa) | Tr(ω̄a)), Tr a = a + a²; reason: the formula reproduces the table of γ on p. 17 (0→00, ω̄→01, 1→11, ω→10); either root of x²+x+1 gives an isomorphic presentation
-- source:
--   arXiv:quant-ph/0608027v2, [[3,1,3;2]] EAQEC code (Sec. 7, pp. 25-26), p. 25

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_07.hex_15.Def_CatalyticQEC_F4
import Definitions.hex_b1.hex_92.Def_CatalyticQEC_Example

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Sec. 7, the [[3,1,3;2]] code (pp. 25-26).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **The `[[3,1,3;2]]` EAQEC code** (Sec. 7, pp. 25-26), with `|0̃10⟩` corrected. (i) `{a : ⟨H₄, a⟩ = 0}` is a
`[3, 1, 3]₄` code; (ii) `γ(H̃₄)` is the matrix (50); (iii) (51) is a symplectic basis and
`span{u₁, v₁, u₂, v₂} = rowspace(H)`; (iv) `C = rowspace(H)^⊥` is a non-degenerate `[[3, 1, 3; 2]]` code of
distance exactly 3; (v) `|0̃00⟩ = (|000⟩ + |110⟩)/√2` spans the joint `+1` eigenspace of `N_{u₁}, N_{u₂},
N_{u₃}`; (vi) `|b̃⟩ = N_{b₁v₁+b₂v₂+b₃v₃}|0̃00⟩` are the states (52), and the printed Pauli products are the
`N_{…}`; (vii) `U_Υ = Σ_b |b̃⟩⟨b|` is (53); (viii) the logical codewords (54). -/
theorem example_3_1_3_2 :
    (Module.finrank F4 exCode = 1 ∧ IsMinDist4 exCode 3) ∧
    (fun r => gammaVec (exHtilde r)) = exH50 ∧
    (IsSymplecticBasis exU exV ∧
      Submodule.span (ZMod 2) {exU 0, exV 0, exU 1, exV 1} =
        Submodule.span (ZMod 2) (Set.range exH50)) ∧
    (Module.finrank (ZMod 2) (perp (Submodule.span (ZMod 2) (Set.range exH50))) = 2 ∧
      iso (perp (perp (Submodule.span (ZMod 2) (Set.range exH50)))) = ⊥ ∧
      IsCodeParams 3 1 2 (perp (Submodule.span (ZMod 2) (Set.range exH50))) ∧
      IsNondegDist (perp (Submodule.span (ZMod 2) (Set.range exH50))) 3 ∧
      ¬ HasDistance (perp (Submodule.span (ZMod 2) (Set.range exH50))) 4) ∧
    ({ψ : Bits (Fin 3) → ℂ | ∀ i, pauliN (exU i) *ᵥ ψ = ψ} =
      ((Submodule.span ℂ {exG} : Submodule ℂ (Bits (Fin 3) → ℂ)) : Set (Bits (Fin 3) → ℂ))) ∧
    ((∀ x : Bits (Fin 3), pauliN (exVLabel x) *ᵥ exG = ex52 x) ∧
      pauliN (exV 0) = tensor3 pauliX 1 pauliX ∧ pauliN (exV 1) = tensor3 pauliZ 1 pauliZ ∧
      pauliN (exV 0 + exV 1) = tensor3 pauliY 1 pauliY ∧
      pauliN (exV 2) = tensor3 pauliX pauliX pauliX ∧
      pauliN (exV 0 + exV 2) = tensor3 1 pauliX 1 ∧
      pauliN (exV 1 + exV 2) = tensor3 pauliY pauliX pauliY ∧
      pauliN (exV 0 + exV 1 + exV 2) = tensor3 pauliZ pauliX pauliZ) ∧
    (∀ y x : Bits (Fin 3), exU53 y x = ex52 x y) ∧
    (∀ m : ZMod 2,
      (exU53 ⊗ₖ (1 : Matrix (Bits (Fin 2)) (Bits (Fin 2)) ℂ)) *ᵥ ex54in m =
        fun p => (1 / 2 : ℂ) * ex52 ![m, p.2 0, p.2 1] p.1) := by sorry

end CatalyticQEC
