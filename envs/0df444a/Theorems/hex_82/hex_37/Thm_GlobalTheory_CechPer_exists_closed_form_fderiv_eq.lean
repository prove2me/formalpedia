-- Prove2me | Theorems.hex_82.hex_37.Thm_GlobalTheory_CechPer_exists_closed_form_fderiv_eq
-- name    : GlobalTheory.CechPer.exists_closed_form_fderiv_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:40:18.657081+00:00
-- url     : https://prove2.me/theorems/823723cc-9749-513a-bbc3-4d51918bf650
-- title:
--   Cech Per: exists closed form fderiv eq
-- statement:
--   The Cech Per construction uses the exists closed form fderiv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedAlgebraicFormFderivUniformised.lean#L50-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedAlgebraicFormFderivUniformised.lean#L50-L72

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_c9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamDerivativeEqZeroOfSymmetricFrameStatement
import Definitions.hex_86.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerDifferentialsFreeCoordinateFormsAbelianStatement
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfValEqZeroStatement
import Definitions.hex_83.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedAlgebraicFormFderivUniformised
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechPer

theorem GlobalTheory.CechPer.exists_closed_form_fderiv_eq (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g)
    (hA : IsAbelianScheme A) (U : A.left.affineOpens) (h : (Fin g → ℂ) → ℂ) (hh : DifferentiableOn ℂ h (pre u.ex U.1))
    (hr : ∀ a, IsReg u.ex U.1 fun z => fderiv ℂ h z (Pi.single a 1)) :
    ∃ ξ : Ω[Sec (str A) U.1⁄ℂ], dOne ℂ _ ξ = 0 ∧ ∀ z ∈ pre u.ex U.1, fderiv ℂ h z = evForm u.ex U.1 z ξ := by sorry
