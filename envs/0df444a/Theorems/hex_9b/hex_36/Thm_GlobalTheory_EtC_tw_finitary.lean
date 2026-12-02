-- Prove2me | Theorems.hex_9b.hex_36.Thm_GlobalTheory_EtC_tw_finitary
-- name    : GlobalTheory.EtC.tw_finitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:45:16.306738+00:00
-- url     : https://prove2.me/theorems/9b36b048-2205-5162-bb57-1a34ea75ed22
-- title:
--   Et C: tw finitary
-- statement:
--   The Et C construction uses the tw finitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistFinitary.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistFinitary.lean#L10-L11

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafOfRingFunctorIsFinitaryStatement
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistRingFunctorPreservesFilteredColimits
import Definitions.hex_a5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistFinitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.tw_finitary : ∀ (q : ℕ) (i : ℤ), Finitary (tw q i) := by sorry
