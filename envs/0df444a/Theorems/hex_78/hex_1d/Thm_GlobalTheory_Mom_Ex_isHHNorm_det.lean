-- Prove2me | Theorems.hex_78.hex_1d.Thm_GlobalTheory_Mom_Ex_isHHNorm_det
-- name    : GlobalTheory.Mom.Ex.isHHNorm_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:48:31.264523+00:00
-- url     : https://prove2.me/theorems/781d9542-c197-4518-8088-32db3c4af34d
-- title:
--   Ex: is HHNorm det
-- statement:
--   The Ex construction uses the is HHNorm det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L321-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L321-L331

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

theorem GlobalTheory.Mom.Ex.isHHNorm_det (μ : Fin (2 * r + k + 1) → ℝ) :
    IsHHNorm (detRep k r) false (2 * r + k + 1) μ (fun _ y _ => y) epsI := by sorry
