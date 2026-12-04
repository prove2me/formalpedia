-- Prove2me | Theorems.hex_7e.hex_a6.Thm_Formalism_L2_SG_NGAnalytic_MassDataLemmas_stepChoiceDataC_of
-- name    : Formalism.L2.SG.NGAnalytic.MassDataLemmas.stepChoiceDataC_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:29:47.17105+00:00
-- url     : https://prove2.me/theorems/7ea65826-4e27-54f3-8787-838b1ee0a934
-- title:
--   Mass Data Lemmas: step Choice Data C of
-- statement:
--   The Mass Data Lemmas construction uses the step Choice Data C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CanonicalAnalyticData.lean#L146-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CanonicalAnalyticData.lean#L146-L184

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_6f.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_Gam1TieCHolds
import Definitions.hex_84.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiniteLevelVolumeOfMeasure
import Definitions.hex_b8.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CanonicalAnalyticData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.LocVol
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic Formalism.L2.SG.NGAnalytic.MassDataLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.NGAnalytic.MassDataLemmas.stepChoiceDataC_of
    (hLS : OnTied fun _ X hb Y u u' X0 ψ =>
      InLevelSAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (canonicalAnalyticData X Y u u' ψ))
    (hMs : OnTied fun _ X hb Y u u' X0 ψ =>
      InMassesAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (canonicalAnalyticData X Y u u' ψ))
    (hCol : OnTied fun _ X hb Y u u' X0 ψ =>
      InColumnsAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (canonicalAnalyticData X Y u u' ψ))
    (hInd : OnTied fun _ X hb Y u u' X0 ψ =>
      InIndicesAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (canonicalAnalyticData X Y u u' ψ))
    (hVol : OnTied fun _ X hb Y u u' X0 ψ =>
      InVolumesAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (canonicalAnalyticData X Y u u' ψ))
    (hKpp : OnTied fun _ X hb Y u u' X0 ψ =>
      KppVolAt X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 (locOf X u u' ψ) (canonicalAnalyticData X Y u u' ψ))
    (hTy : OnTied fun D X hb Y u u' X0 ψ =>
      InTypedC X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') 0 0 1 (F0 := X.Fu u) (what₂ := Y.what₂ u)
        (fun _ => 0) (pairSys0 u u' (X.Fu u) (Y.what₂ u)) Y.M Y.δ (fun _ => idx0 D) (fun _ => idx0 D) (fun _ => 0))
    (hPC : OnTied fun _ X _ _ u u' _ ψ => ProdConv X u u' ψ)
    (hPr : OnTied fun _ X _ _ u u' _ _ => PrimX X u ∧ PrimX X u')
    (hKap : OnTied fun _ X _ _ u u' _ _ => KapX X u u')
    (hNu : OnTied fun _ X _ _ u u' _ _ => Formalism.L2.SG.RealObj.InNuX X u u' 1 ∧ Formalism.L2.SG.RealObj.InInfinityX X u u' 1)
    (hPos : OnTied fun _ X hb Y u u' X0 ψ => (bk0 X hb Y u u' X0 ψ).Pos)
    (hFV : OnTied fun D X hb Y u u' X0 ψ =>
      FrameVolAt X hb Y u u' X0 ψ 0 0 1 (F0 := X.Fu u) (what₂ := Y.what₂ u) (fun _ => 0)
        (pairSys0 u u' (X.Fu u) (Y.what₂ u)) (fun _ => idx0 D) (fun _ => idx0 D) (fun _ => 0)) :
    StepChoiceConstantsC := by sorry
