-- Prove2me | Theorems.hex_54.hex_46.Thm_GlobalTheory_Mom_Ex_minor_top
-- name    : GlobalTheory.Mom.Ex.minor_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:48:21.121662+00:00
-- url     : https://prove2.me/theorems/5446e77f-8d74-4c3a-a6c3-f9ab7da19d4e
-- title:
--   Ex: minor top
-- statement:
--   The Ex construction uses the minor top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L268-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L268-L271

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

theorem GlobalTheory.Mom.Ex.minor_top (M : Mat k r) (I : Idx k r (2 * r + k + 1)) : minorIJ M I I = M.det := by sorry
