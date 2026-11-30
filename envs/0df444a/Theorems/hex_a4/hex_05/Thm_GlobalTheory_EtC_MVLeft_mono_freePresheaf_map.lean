-- Prove2me | Theorems.hex_a4.hex_05.Thm_GlobalTheory_EtC_MVLeft_mono_freePresheaf_map
-- name    : GlobalTheory.EtC.MVLeft.mono_freePresheaf_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:53:19.017136+00:00
-- url     : https://prove2.me/theorems/a40598b3-2f35-5d78-b752-8da6600208a9
-- title:
--   MVLeft: mono free Presheaf map
-- statement:
--   The MVLeft construction uses the mono free Presheaf map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoFreeEtaleMayerVietorisLeftMap.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoFreeEtaleMayerVietorisLeftMap.lean#L11-L18

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoFreeEtaleMayerVietorisLeftMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MVLeft

theorem GlobalTheory.EtC.MVLeft.mono_freePresheaf_map (R : Type) [CommRing R] {P Q : PSh} (f : P ⟶ Q) [Mono f] : Mono ((freeP R).map f) := by sorry
