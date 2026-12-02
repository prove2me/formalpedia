-- Prove2me | Theorems.hex_8b.hex_31.Thm_GlobalTheory_UPel_HT_Gen_isSimpleRing_of_central_idem
-- name    : GlobalTheory.UPel.HT.Gen.isSimpleRing_of_central_idem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:41.117684+00:00
-- url     : https://prove2.me/theorems/8b31f172-f436-5910-a67d-9b899f8717d8
-- title:
--   Gen: is Simple Ring of central idem
-- statement:
--   The Gen construction uses the is Simple Ring of central idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSimpleRingOfCentralIdem.lean#L99-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSimpleRingOfCentralIdem.lean#L99-L129

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsReducedTensorIntNumberField
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfCentralIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open NumberField
open scoped TensorProduct

theorem GlobalTheory.UPel.HT.Gen.isSimpleRing_of_central_idem {R : Type} [Ring R] [IsSemisimpleRing R] [Nontrivial R]
    (h : ∀ e : R, IsIdempotentElem e → (∀ y, e * y = y * e) → e = 0 ∨ e = 1) : IsSimpleRing R := by sorry
