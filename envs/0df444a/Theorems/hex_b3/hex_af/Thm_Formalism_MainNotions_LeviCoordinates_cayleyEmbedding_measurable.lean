-- Prove2me | Theorems.hex_b3.hex_af.Thm_Formalism_MainNotions_LeviCoordinates_cayleyEmbedding_measurable
-- name    : Formalism.MainNotions.LeviCoordinates.cayleyEmbedding_measurable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:19:39.026294+00:00
-- url     : https://prove2.me/theorems/b3aff5f0-f853-4ac3-955d-054ffe59ceb4
-- title:
--   Levi Coordinates: cayley Embedding measurable
-- statement:
--   The Levi Coordinates construction uses the cayley Embedding measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FramedTwoCoboundaries.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FramedTwoCoboundaries.lean#L33-L38

import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
import Definitions.hex_f4.hex_59.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SigmaFiniteRestrictSubgroup
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_84.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FramedTwoCoboundaries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem Formalism.MainNotions.LeviCoordinates.cayleyEmbedding_measurable {P : Mat k r} (hP : IsCayleyU k r ε P) : MeasurableEmbedding (cayleyEmbedding (ε := ε) P) := by sorry
