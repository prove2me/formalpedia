-- Prove2me | Theorems.hex_95.hex_b7.Thm_GlobalTheory_KeyUnitModels_norm_bounds
-- name    : GlobalTheory.KeyUnitModels.norm_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:27:06.349949+00:00
-- url     : https://prove2.me/theorems/95b7ab52-52e0-540c-9600-762da1e040b7
-- title:
--   Key Unit Models: norm bounds
-- statement:
--   The Key Unit Models construction uses the norm bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeyScalarIsUnitOnIntegralModels.lean#L36-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeyScalarIsUnitOnIntegralModels.lean#L36-L58

import Mathlib
import Definitions.hex_10.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeyInputAtChartPoint
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotPoleOfBounded
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalAtOfUnif
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtendOfIntegralAtDvr
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingOfUnitBall
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_81.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreimmersionFlatValuationSubringBaseRingStatement
import Definitions.hex_e5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationSubringDedekindOpenImmersionStatement
import Definitions.hex_88.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArcPropertyLocalisationBaseChangeOfModelStatement
import Definitions.hex_cc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitFibresLocalisedModelBaseChangeStatement
import Definitions.hex_c6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitThetaKeyRuleOpenModelChartStatement
import Definitions.hex_3c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitThetaKeyScalarGoodReductionChartStatement
import Definitions.hex_86.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratingFrameUnitChangeToChartStatement
import Definitions.hex_3e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFibrePowerAndExternalTensorSectionNonzeroCloStatement
import Definitions.hex_85.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineSectionsExternalTensorPowerFibreStatement
import Definitions.hex_87.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeRigidifiedSectionOfScalarMultiplStatement
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfArcsAndGoodReductionPointsStatement
import Definitions.hex_c2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyScalarIsUnitOnIntegralModels
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FlagMod_ev_spMap
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_75.hex_97.Thm_GlobalTheory_FrameCmp_ev_spMap
import Theorems.hex_44.hex_8d.Thm_GlobalTheory_KS_PtDual_ev_res
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_d8.hex_52.Thm_GlobalTheory_PsiAbelian_ev_res
import Theorems.hex_c6.hex_14.Thm_GlobalTheory_SS_WtRat_ev_res
import Theorems.hex_ee.hex_00.Thm_GlobalTheory_SS_WtRat_ev_spMap
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
open GlobalTheory.LocM (KeyAt)
open GlobalTheory.FlagMod (GChart ev tau tau_le le_preimage_comp)
open scoped LaurentSeries
noncomputable section
open GlobalTheory GlobalTheory.KeyUnitModels
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
open GlobalTheory.FlagMod (ev_res ev_spMap le_preimage_mono)

theorem GlobalTheory.KeyUnitModels.norm_bounds {κ : KeyRule} (hκ : IsKeyRule κ) (x : KeyIn ℂ) {τ Mx : Matrix (Fin x.P.g) (Fin x.P.g) ℂ}
    {a b : Fin x.P.g → ℂ} {c₀ : ℂ} (hab : GlobalTheory.KeyPow.charHalf _ a b) (hc : c₀ ≠ 0)
    (hN : GlobalTheory.KeyPow.NormalAt x τ Mx a b c₀) {C : ℝ} (hC : 0 < C) (h₁ : C⁻¹ ≤ ‖Mx.det‖ / ‖c₀‖ ^ 2)
    (h₂ : ‖Mx.det‖ / ‖c₀‖ ^ 2 ≤ C) : ‖(κ ℂ x : ℂ)‖ ≤ C ^ 4 ∧ ‖(κ ℂ x : ℂ)⁻¹‖ ≤ C ^ 4 := by sorry
