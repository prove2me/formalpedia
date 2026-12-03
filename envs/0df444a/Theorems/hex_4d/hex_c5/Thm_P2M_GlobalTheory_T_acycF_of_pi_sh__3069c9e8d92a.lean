-- Prove2me | Theorems.hex_4d.hex_c5.Thm_P2M_GlobalTheory_T_acycF_of_pi_sh__3069c9e8d92a
-- name    : P2M_GlobalTheory_T_acycF_of_pi_sh__3069c9e8d92a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:31:47.976926+00:00
-- url     : https://prove2.me/theorems/4dc5f33b-961f-5723-bc2d-1b2ec63ca812
-- title:
--   P2 M Global Theory T acyc F of pi sh  3069c9e8d92a: P2 M Global Theory T acyc F of pi sh  3069c9e8d92a
-- statement:
--   The P2 M Global Theory T acyc F of pi sh  3069c9e8d92a construction uses the P2 M Global Theory T acyc F of pi sh  3069c9e8d92a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AcycFOfPiShStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AcycFOfPiShStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcycFOfPiSh
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcycFOfPiShStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_acycF_of_pi_sh__3069c9e8d92a : ∀ (R : Type) [CommRing R] (F : Shv R) (ι : Type) [Finite ι] (T : ι → Type) [∀ i, CommRing (T i)] (B : Type) [CommRing B], Nonempty (B ≃+* (∀ i, T i)) → (∀ i, SH (T i)) → AcycF R (sp B) F := by sorry

alias «GlobalTheory».«T».«acycF_of_pi_sh'» := P2M_GlobalTheory_T_acycF_of_pi_sh__3069c9e8d92a
