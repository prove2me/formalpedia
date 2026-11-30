-- Prove2me | Theorems.hex_4b.hex_24.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InternalDirectSumCriteria_not_partsSum_repeated
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.not_partsSum_repeated
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:01:48.849561+00:00
-- url     : https://prove2.me/theorems/4b245c82-6161-4763-9f00-0d20ae34f4fd
-- title:
--   Internal Direct Sum Criteria: not parts Sum repeated
-- statement:
--   The Internal Direct Sum Criteria construction uses the not parts Sum repeated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/InternalDirectSumOfParts.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/InternalDirectSumOfParts.lean#L37-L42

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.not_partsSum_repeated (R : Ranks) :
    ¬ PartsSum R (fun _ => ℂ) (fun _ (_ : Bool) => (⊤ : Submodule ℂ ℂ)) := by sorry
