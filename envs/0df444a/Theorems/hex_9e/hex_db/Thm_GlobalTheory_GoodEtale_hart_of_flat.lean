-- Prove2me | Theorems.hex_9e.hex_db.Thm_GlobalTheory_GoodEtale_hart_of_flat
-- name    : GlobalTheory.GoodEtale.hart_of_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:55:10.904481+00:00
-- url     : https://prove2.me/theorems/9edb9f1c-f27e-5933-9a50-3d71b0b220cb
-- title:
--   Good Etale: hart of flat
-- statement:
--   The Good Etale construction uses the hart of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHartogsPropertyHeightOnePrimesOfFlat.lean#L9-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHartogsPropertyHeightOnePrimesOfFlat.lean#L9-L71

import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_95.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStalkIdealOfCodimOne
import Definitions.hex_3b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHartogsPropertyHeightOnePrimesOfFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.GoodEtale

theorem GlobalTheory.GoodEtale.hart_of_flat : ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (B : Type) [CommRing B] [Algebra A B] [Module.Flat A B], GlobalTheory.GoodEtale.Hart A B B := by sorry
