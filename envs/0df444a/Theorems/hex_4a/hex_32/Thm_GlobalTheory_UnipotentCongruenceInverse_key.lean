-- Prove2me | Theorems.hex_4a.hex_32.Thm_GlobalTheory_UnipotentCongruenceInverse_key
-- name    : GlobalTheory.UnipotentCongruenceInverse.key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:20:03.191768+00:00
-- url     : https://prove2.me/theorems/4a328640-88a6-55d6-8b66-0f0aa649e818
-- title:
--   Unipotent Congruence Inverse: key
-- statement:
--   The Unipotent Congruence Inverse construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Decomposition.lean#L21-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Decomposition.lean#L21-L40

import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_91.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Decomposition
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.UnipotentCongruenceInverse
variable {R M : Type} [CommRing R] [Ring M] [Algebra R M]

theorem GlobalTheory.UnipotentCongruenceInverse.key {e : R} {k K h h' a b : M} (hKk : K * k = 1) (hh : h' * h = 1)
    (hK : (1 - e) • (K - 1) = 0) (hhe : (1 - e) • (h - 1) = 0)
    (ha : (1 - k) * a = e • (1 : M)) (hb : b * (1 - h') = e • (1 : M)) :
    (K - 1) * (1 - (b - a) * (h - 1)) = h - 1 := by sorry
