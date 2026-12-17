-- Prove2me | Theorems.hex_88.hex_b7.Thm_GlobalTheory_BoxPowerProbe_premises_met
-- name    : GlobalTheory.BoxPowerProbe.premises_met
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:27:45.659892+00:00
-- url     : https://prove2.me/theorems/88b7c521-2a5c-5bea-b4ba-3b1592f7ec0d
-- title:
--   Box Power Probe: premises met
-- statement:
--   The Box Power Probe construction uses the premises met property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ConclusionNotEmpty.lean#L115-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ConclusionNotEmpty.lean#L115-L122

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerRosatiTauBalAction
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Definitions.hex_5c.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_InhTate
import Definitions.hex_e6.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ConclusionNotEmpty
import Theorems.hex_e2.hex_6d.Thm_GlobalTheory_PowActProbe_premises_met
import Theorems.hex_88.hex_7b.Thm_GlobalTheory_PowBalanceProbe_premises_met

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Out.InhTate
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BoxPowerProbe

theorem GlobalTheory.BoxPowerProbe.premises_met (m : ℤ) (n : ℕ) :
    ∃ (D' : DegPre InhTate.R) (pD : IsPowDeg D' tatePre n),
      (∀ i, 𝟙 _ ≫ pD.pw.pr i = pD.pw.pr i ≫ 𝟙 _) ∧ RosatiAdj tatePre.P.A tatePre.P.L (𝟙 _) (𝟙 _) ∧
      (∀ y : ℤ, tatePre.c (m * y) = tatePre.c y ≫ 𝟙 _) ∧
      tatePre.TauBal (𝟙 _) (𝟙 _) (fun y : ℤ => m * y) (fun y : ℤ => m * y) := by sorry
