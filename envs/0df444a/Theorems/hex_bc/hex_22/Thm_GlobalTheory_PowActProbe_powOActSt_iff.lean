-- Prove2me | Theorems.hex_bc.hex_22.Thm_GlobalTheory_PowActProbe_powOActSt_iff
-- name    : GlobalTheory.PowActProbe.powOActSt_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:04:16.269606+00:00
-- url     : https://prove2.me/theorems/bc22db95-6c3c-5234-80cf-0a41e4460679
-- title:
--   Pow Act Probe: pow OAct St iff
-- statement:
--   The Pow Act Probe construction uses the pow OAct St iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ExistsPowWithAction.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ExistsPowWithAction.lean#L35-L44

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BoxRosati
import Definitions.hex_c7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowOActOfGlobalFns
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesDvrAdmissibleXIdeal
import Definitions.hex_1a.hex_2b.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsPowWithAction
import Theorems.hex_9b.hex_ec.Thm_GlobalTheory_FamGerm_Pt1_Transl_smul
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_1b.hex_25.Thm_GlobalTheory_UT_CoefVal_HV_smul
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowActProbe

theorem GlobalTheory.PowActProbe.powOActSt_iff : PowOActSt ↔
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (V : Type) [CommRing V] [IsDomain V]
      [IsDiscreteValuationRing V] (t : SAB H (Sp V)) (P : PELUnif (maximalIdeal V) t)
      (n : ℕ) (D' : DegData V (maximalIdeal V)) (pD : IsPowDeg D'.toPre P.D.toPre n),
      ∃ (M : Module (𝓞 E) D'.toPre.X) (oD' : @DegPre.OAct V _ _ (𝓞 E) _ H.starRing D'.toPre M),
        (∀ (a : 𝓞 E) (x : D'.toPre.X) (i : Fin n),
          pD.xe (M.toDistribMulAction.toMulAction.toSMul.smul a x) i =
            P.mod.toDistribMulAction.toMulAction.toSMul.smul a (pD.xe x i)) ∧
        ∀ (a : 𝓞 E) (i : Fin n), (letI := H.starRing; oD'.onB.act a) ≫ pD.pw.pr i =
          pD.pw.pr i ≫ (letI := H.starRing; P.oD.onB.act a) := by sorry
