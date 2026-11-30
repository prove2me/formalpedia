-- Prove2me | Theorems.hex_95.hex_87.Thm_GroundTheory_Automorphic_Adele2_measurableSet_unitBall2
-- name    : GroundTheory.Automorphic.Adele2.measurableSet_unitBall2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:43:42.558174+00:00
-- url     : https://prove2.me/theorems/9587e1e8-49d8-58db-8154-8b51d78266ff
-- title:
--   Adele2: measurable Set unit Ball2
-- statement:
--   The Adele2 construction uses the measurable Set unit Ball2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IdeleModuleDetOfMemMaxCompact.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IdeleModuleDetOfMemMaxCompact.lean#L120-L121

import Mathlib
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}

theorem GroundTheory.Automorphic.Adele2.measurableSet_unitBall2 : MeasurableSet (unitBall2 : Set (Fin 2 → 𝔸[K])) := by sorry
