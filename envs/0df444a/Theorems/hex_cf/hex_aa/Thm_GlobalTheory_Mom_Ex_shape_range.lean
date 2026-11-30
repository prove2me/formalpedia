-- Prove2me | Theorems.hex_cf.hex_aa.Thm_GlobalTheory_Mom_Ex_shape_range
-- name    : GlobalTheory.Mom.Ex.shape_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:56:01.602053+00:00
-- url     : https://prove2.me/theorems/cfaa8e0d-de8b-59df-9bee-a5dca54a0ecf
-- title:
--   Ex: shape range
-- statement:
--   The Ex construction uses the shape range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L360-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L360-L372

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
attribute [instance] HRep.nG HRep.iP
variable {k r : ℕ}
open GlobalTheory.Mom.Ex
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] subsingleton_idx_top
attribute [local instance] subsingleton_idx_zero

theorem GlobalTheory.Mom.Ex.shape_range : IsShape 1 0 ![-(1001/2), -(1999/2)] 500 ∧ IsRange 1 0 ![-(1001/2), -(1999/2)] 1 499 3 := by sorry
