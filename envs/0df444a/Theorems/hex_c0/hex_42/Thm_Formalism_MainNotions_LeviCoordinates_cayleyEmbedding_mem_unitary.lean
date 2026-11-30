-- Prove2me | Theorems.hex_c0.hex_42.Thm_Formalism_MainNotions_LeviCoordinates_cayleyEmbedding_mem_unitary
-- name    : Formalism.MainNotions.LeviCoordinates.cayleyEmbedding_mem_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:18:14.205358+00:00
-- url     : https://prove2.me/theorems/c042ba60-0144-5e99-afe7-c24e18e12a4d
-- title:
--   Levi Coordinates: cayley Embedding mem unitary
-- statement:
--   The Levi Coordinates construction uses the cayley Embedding mem unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FramedTwoCoboundaries.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FramedTwoCoboundaries.lean#L40-L52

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

theorem Formalism.MainNotions.LeviCoordinates.cayleyEmbedding_mem_unitary {P : Mat k r} (hP : IsCayleyU k r ε P) (g : Formalism.REAL.UJ ε) :
    Matrix.of (cayleyEmbedding P g) ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r) := by sorry
