-- Prove2me | Theorems.hex_c8.hex_db.Thm_GlobalTheory_T_le_map_comap_of_le_conj_maximal_cmData
-- name    : GlobalTheory.T.le_map_comap_of_le_conj_maximal_cmData
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:31:09.847998+00:00
-- url     : https://prove2.me/theorems/c8dbcf98-f496-5da3-b217-2767e80d6df8
-- title:
--   T: le map comap of le conj maximal cm Data
-- statement:
--   The T construction uses the le map comap of le conj maximal cm Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeMapComapOfLeConjMaximalCmDataStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeMapComapOfLeConjMaximalCmDataStatement.lean#L6-L7

import Mathlib
import Definitions.hex_96.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeMapComapOfLeConjMaximalCmData
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_b1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeMapComapOfLeConjMaximalCmDataStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.le_map_comap_of_le_conj_maximal_cmData : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E], Formalism.BasicNotions.CMData F E → ∀ (P Q : Ideal (𝓞 E)), Q.IsMaximal → P ≤ Q → P ≤ Q.comap (RingOfIntegers.mapRingHom (starRingEnd E)) → P ≤ Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (Q.comap (algebraMap (𝓞 F) (𝓞 E))) := by sorry
