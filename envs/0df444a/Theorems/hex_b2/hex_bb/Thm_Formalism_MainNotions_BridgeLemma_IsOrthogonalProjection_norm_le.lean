-- Prove2me | Theorems.hex_b2.hex_bb.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_norm_le
-- name    : Formalism.MainNotions.BridgeLemma.IsOrthogonalProjection.norm_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:48:42.22323+00:00
-- url     : https://prove2.me/theorems/b2bb2a0b-81b2-5288-bddf-654f7d447147
-- title:
--   Is Orthogonal Projection: norm le
-- statement:
--   The Is Orthogonal Projection construction uses the norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/WeightedProjectionSumSelfAdjoint.lean#L34-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/WeightedProjectionSumSelfAdjoint.lean#L34-L49

import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
import Definitions.hex_a5.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_WeightedProjectionSumSelfAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S ContinuousLinearMap
open scoped InnerProductSpace
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem Formalism.MainNotions.BridgeLemma.IsOrthogonalProjection.norm_le {P : E →L[ℂ] E} (h : IsOrthogonalProjection P) (x : E) : ‖P x‖ ≤ ‖x‖ := by sorry
