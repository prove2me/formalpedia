-- Prove2me | Theorems.hex_64.hex_a8.Thm_GlobalTheory_ThetaDefect_isDiscrete_intRange
-- name    : GlobalTheory.ThetaDefect.isDiscrete_intRange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:33:15.411885+00:00
-- url     : https://prove2.me/theorems/64a8105d-f738-4191-9888-3d0b08f6e25f
-- title:
--   Theta Defect: is Discrete int Range
-- statement:
--   The Theta Defect construction uses the is Discrete int Range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFactorHolomorphicSolution.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFactorHolomorphicSolution.lean#L10-L13

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_db.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorHolomorphicSolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaDefect

theorem GlobalTheory.ThetaDefect.isDiscrete_intRange : IsDiscrete (Set.range fun n : ℤ => (n : ℂ)) := by sorry
