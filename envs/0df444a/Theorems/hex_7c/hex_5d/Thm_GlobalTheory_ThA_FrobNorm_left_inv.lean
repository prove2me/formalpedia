-- Prove2me | Theorems.hex_7c.hex_5d.Thm_GlobalTheory_ThA_FrobNorm_left_inv
-- name    : GlobalTheory.ThA.FrobNorm.left_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:57:21.961058+00:00
-- url     : https://prove2.me/theorems/7c5db481-fdac-51c0-99ce-24f325a32650
-- title:
--   Frob Norm: left inv
-- statement:
--   The Frob Norm construction uses the left inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqEqTrace.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqEqTrace.lean#L45-L49

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqEqTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.FrobNorm
variable {k r : ℕ}

theorem GlobalTheory.ThA.FrobNorm.left_inv {g : B.Mat k r} (hg : g ∈ B.GV k r) : Hpk k r * gᴴ * Hpk k r * g = 1 := by sorry
