-- Prove2me | Theorems.hex_d6.hex_68.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InternalDirectSumCriteria_not_partsSum_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.not_partsSum_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:01:43.61204+00:00
-- url     : https://prove2.me/theorems/d668fbfc-adcc-4fdd-bda4-4326bc8054cf
-- title:
--   Internal Direct Sum Criteria: not parts Sum zero
-- statement:
--   The Internal Direct Sum Criteria construction uses the not parts Sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/InternalDirectSumOfParts.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/InternalDirectSumOfParts.lean#L44-L48

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_32.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InternalDirectSumOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
open Formalism.BasicNotions
universe u v

theorem GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.not_partsSum_zero (R : Ranks) :
    ¬ PartsSum R (fun _ => ℂ) (fun _ (_ : Unit) => (⊥ : Submodule ℂ ℂ)) := by sorry
