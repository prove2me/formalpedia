-- Prove2me | Theorems.hex_d6.hex_56.Thm_PositivityTheory_ThKCT_Unf_fc_cols
-- name    : PositivityTheory.ThKCT.Unf.fc_cols
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:50:25.589035+00:00
-- url     : https://prove2.me/theorems/d656160a-9b22-5df1-bc26-67372994615f
-- title:
--   Unf: fc cols
-- statement:
--   The Unf construction uses the fc cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/FcCols.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/FcCols.lean#L35-L44

import Definitions.hex_ee.hex_11.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfParH
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_7b.hex_bc.Def_Development_WeilBound_ThetaLifts_SmallCones_FcCols
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKCT.Fr PositivityTheory.PlacePermOperatorBicommutantSpan
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.SW (hypJ)
variable {K : Type} [CommRing K]

theorem PositivityTheory.ThKCT.Unf.fc_cols {n m : ℕ} {x y : Fin n → K} {ι : Matrix (Fin n) (Fin m) K} {g : Matrix (Fin n) (Fin n) K} {a b d : K}
    {r w : Fin m → K} {U : Matrix (Fin m) (Fin m) K} (e : g * fc x y ι = fc x y ι * pm a b r d w U) :
    g *ᵥ x = a • x ∧ g *ᵥ y = b • x + d • y + ι *ᵥ w ∧ g * ι = Matrix.vecMulVec x r + ι * U := by sorry
