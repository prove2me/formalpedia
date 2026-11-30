-- Prove2me | Theorems.hex_56.hex_0c.Thm_GlobalTheory_AutFunCounterexample_GA_ext
-- name    : GlobalTheory.AutFunCounterexample.GA_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:45:23.771326+00:00
-- url     : https://prove2.me/theorems/560c7ab3-e1e1-4a18-9b62-ebad7ed802b0
-- title:
--   Aut Fun Counterexample: GA ext
-- statement:
--   The Aut Fun Counterexample construction uses the GA ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EmbRelExistsUnique.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EmbRelExistsUnique.lean#L25-L26

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AutFunCounterexample
open Matrix Formalism.UG
variable {D : D7}

theorem GlobalTheory.AutFunCounterexample.GA_ext (V : HSp D) {g h : GA D V} (e : (matHom V g).1 = (matHom V h).1) : g = h := by sorry
