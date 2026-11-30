-- Prove2me | Theorems.hex_4e.hex_05.Thm_GlobalTheory_DepthBoundProbe_one_le_DF
-- name    : GlobalTheory.DepthBoundProbe.one_le_DF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:27:29.656396+00:00
-- url     : https://prove2.me/theorems/4e05dd12-7a6e-52b0-9a4f-496101d65877
-- title:
--   Depth Bound Probe: one le DF
-- statement:
--   The Depth Bound Probe construction uses the one le DF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/OrientationExclusive.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/OrientationExclusive.lean#L90-L99

import Mathlib
import Definitions.hex_1b.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_H1algStatement
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OrientationExclusive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DepthBoundProbe
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}

theorem GlobalTheory.DepthBoundProbe.one_le_DF (Tp : ParamsT D L P) (hK : DV.KapDef D) {j : ℕ} (hj : InR D j) (τ : D.what₂.Tau) :
    1 ≤ WeightAlgebra.DF (lR Tp hK j) := by sorry
