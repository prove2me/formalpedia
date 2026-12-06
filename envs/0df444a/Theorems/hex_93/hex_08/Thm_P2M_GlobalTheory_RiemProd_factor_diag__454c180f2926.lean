-- Prove2me | Theorems.hex_93.hex_08.Thm_P2M_GlobalTheory_RiemProd_factor_diag__454c180f2926
-- name    : P2M_GlobalTheory_RiemProd_factor_diag__454c180f2926
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:09:30.919384+00:00
-- url     : https://prove2.me/theorems/93087217-3c7f-573f-9057-8520db749034
-- title:
--   P2 M Global Theory Riem Prod factor diag  454c180f2926: P2 M Global Theory Riem Prod factor diag  454c180f2926
-- statement:
--   The P2 M Global Theory Riem Prod factor diag  454c180f2926 construction uses the P2 M Global Theory Riem Prod factor diag  454c180f2926 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannDataProductProjection.lean#L31-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannDataProductProjection.lean#L31-L67

import Mathlib
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
import Definitions.hex_c9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDualFormIndep
import Definitions.hex_b8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDataProductProjection
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open Limits MonoidalCategory CartesianMonoidalCategory GlobalTheory.VB
open scoped ComplexOrder
open MonObj
open GlobalTheory.CechPic (Pic cls lam)
noncomputable section
open GlobalTheory GlobalTheory.RiemProd
open RiemIndep
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A'] {L : LB A.left} {L' : LB A'.left} {g g' : ℕ}

theorem P2M_GlobalTheory_RiemProd_factor_diag__454c180f2926 (u : HolUnif A L g) (u' : HolUnif A' L' g') (ψ : A ⟶ A')
    (T : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (hT : ∀ z, u'.ex (T z) = u.ex z ≫ ψ)
    {H : Matrix (Fin g') (Fin g') ℂ} {χ : u'.Λ → ℂ}
    (hA : u'.IsAH H χ) (l : u.Λ) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ (diagLB L' ψ).U i →
      (linCombUnif u u' _ _ ![1, -2, 1] (covers₂ u u' ψ T hT)).fr i z =
        c * Complex.exp (Real.pi * (2 * hermForm H (T z) (T l)) + Real.pi / 2 * (2 * hermForm H (T l) (T l))) *
          (linCombUnif u u' _ _ ![1, -2, 1] (covers₂ u u' ψ T hT)).fr i (z + l) := by sorry

alias «GlobalTheory».«RiemProd».«factor_diag₂» := P2M_GlobalTheory_RiemProd_factor_diag__454c180f2926
