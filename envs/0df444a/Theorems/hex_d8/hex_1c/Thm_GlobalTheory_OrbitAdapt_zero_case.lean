-- Prove2me | Theorems.hex_d8.hex_1c.Thm_GlobalTheory_OrbitAdapt_zero_case
-- name    : GlobalTheory.OrbitAdapt.zero_case
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:10:05.505983+00:00
-- url     : https://prove2.me/theorems/d81c41bf-3c96-5bcf-a093-422c07e7b5b0
-- title:
--   Orbit Adapt: zero case
-- statement:
--   The Orbit Adapt construction uses the zero case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortRuleChangeMat.lean#L165-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortRuleChangeMat.lean#L165-L185

import Mathlib
import Definitions.hex_19.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortRuleChangeOfCongr
import Definitions.hex_d2.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedCongr
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumsSpan
import Definitions.hex_da.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortRuleChangeMat
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.OrbitAdapt
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence GlobalTheory.ShortMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.OrbitAdapt.zero_case (D : D7) (V : Formalism.BasicNotions.TH.HSp D) (hL : Formalism.IndefR.Bridge.hLat V 1 = stdLat D.host.E V.rank)
    (Λ : GenLat D.host.E V.rank) (hT : Λ.TrivAt 0) :
    (∀ w, w ∈ Λ.La ↔ (fun b => star (w b)) ∈ Formalism.IndefR.Bridge.hLat V (Formalism.IndefR.FWT.fin V 1)) ∧
      (∀ b, Formalism.IndefR.FWT.SplitOffBad V b 1) ∧ ∀ m, Λ.TrivAt m := by sorry
