-- Prove2me | Theorems.hex_a8.hex_4b.Thm_Formalism_MainNotions_LeviCoordinates_cayleyEmbedding_map_haar
-- name    : Formalism.MainNotions.LeviCoordinates.cayleyEmbedding_map_haar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:18:13.291072+00:00
-- url     : https://prove2.me/theorems/a84b9b9b-391d-5ad5-9ff2-9ed9b131fa93
-- title:
--   Levi Coordinates: cayley Embedding map haar
-- statement:
--   The Levi Coordinates construction uses the cayley Embedding map haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FramedTwoCoboundaries.lean#L54-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FramedTwoCoboundaries.lean#L54-L84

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

theorem Formalism.MainNotions.LeviCoordinates.cayleyEmbedding_map_haar {P : Mat k r} (hP : IsCayleyU k r ε P) :
    IsHaarOn (Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) ((Formalism.REAL.muG ε).map (cayleyEmbedding P)) := by sorry
