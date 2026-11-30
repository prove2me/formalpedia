-- Prove2me | Theorems.hex_c8.hex_9a.Thm_GlobalTheory_T_card_decomposition_group_eq_local_degree
-- name    : GlobalTheory.T.card_decomposition_group_eq_local_degree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:20:20.83634+00:00
-- url     : https://prove2.me/theorems/c89a6105-623e-5ffc-82e5-905db1adda33
-- title:
--   T: card decomposition group eq local degree
-- statement:
--   The T construction uses the card decomposition group eq local degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardDecompositionGroupEqLocalDegreeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardDecompositionGroupEqLocalDegreeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_be.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardDecompositionGroupEqLocalDegree
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_9e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardDecompositionGroupEqLocalDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_decomposition_group_eq_local_degree : ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (v w : HeightOneSpectrum (𝓞 E)), v ∈ placesOver E l → w ∈ placesOver E l → Nat.card (MulAction.stabilizer (E ≃ₐ[ℚ] E) v.asIdeal) = locDeg E w := by sorry
