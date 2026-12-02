-- Prove2me | Theorems.hex_6b.hex_e7.Thm_P2M_GlobalTheory_T_excisionConeMap_quasiIso__16c2ac537839
-- name    : P2M_GlobalTheory_T_excisionConeMap_quasiIso__16c2ac537839
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:05:10.210007+00:00
-- url     : https://prove2.me/theorems/6be776b8-c7d9-54c2-ad0b-6d3a7b64affd
-- title:
--   P2 M Global Theory T excision Cone Map quasi Iso  16c2ac537839: P2 M Global Theory T excision Cone Map quasi Iso  16c2ac537839
-- statement:
--   The P2 M Global Theory T excision Cone Map quasi Iso  16c2ac537839 construction uses the P2 M Global Theory T excision Cone Map quasi Iso  16c2ac537839 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExcisionConeMapQuasiIsoStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExcisionConeMapQuasiIsoStatement.lean#L9-L10

import Mathlib
import Definitions.hex_47.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExcisionConeMapQuasiIso
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_c1.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayMapCompAlgebraMap
import Definitions.hex_6a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExcisionConeMapQuasiIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_excisionConeMap_quasiIso__16c2ac537839 : ∀ (R : Type) [CommRing R] (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A'] (f : A), IsExcisionNbhd A A' f → QuasiIso (excisionConeMap R A A' f) := by sorry

alias «GlobalTheory».«T».«excisionConeMap_quasiIso'» := P2M_GlobalTheory_T_excisionConeMap_quasiIso__16c2ac537839
