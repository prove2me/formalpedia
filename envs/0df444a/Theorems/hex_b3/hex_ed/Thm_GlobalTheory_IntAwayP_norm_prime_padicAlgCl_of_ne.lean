-- Prove2me | Theorems.hex_b3.hex_ed.Thm_GlobalTheory_IntAwayP_norm_prime_padicAlgCl_of_ne
-- name    : GlobalTheory.IntAwayP.norm_prime_padicAlgCl_of_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:28:17.556215+00:00
-- url     : https://prove2.me/theorems/b3ed2942-879a-4780-9bad-f19289a54456
-- title:
--   Int Away P: norm prime padic Alg Cl of ne
-- statement:
--   The Int Away P construction uses the norm prime padic Alg Cl of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicNormsAndIntegrality.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicNormsAndIntegrality.lean#L15-L22

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_85.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityFromPadicNormBound
import Definitions.hex_74.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingPadicAlgClPlace
import Definitions.hex_c9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicNormsAndIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.IntAwayP

theorem GlobalTheory.IntAwayP.norm_prime_padicAlgCl_of_ne (ℓ p : ℕ) [hℓ : Fact ℓ.Prime] (hp : p.Prime) (h : ℓ ≠ p) :
    ‖(p : PadicAlgCl ℓ)‖ = 1 := by sorry
