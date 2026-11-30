-- Prove2me | Theorems.hex_c9.hex_3b.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_compl
-- name    : Formalism.MainNotions.BridgeLemma.IsOrthogonalProjection.compl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:23:20.748057+00:00
-- url     : https://prove2.me/theorems/c93b5068-e547-5614-902a-1e0860154b99
-- title:
--   Is Orthogonal Projection: compl
-- statement:
--   The Is Orthogonal Projection construction uses the compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/WeightedProjectionSumSelfAdjoint.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/WeightedProjectionSumSelfAdjoint.lean#L24-L32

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

theorem Formalism.MainNotions.BridgeLemma.IsOrthogonalProjection.compl {P : E →L[ℂ] E} (h : IsOrthogonalProjection P) : IsOrthogonalProjection (ContinuousLinearMap.id ℂ E - P) := by sorry
