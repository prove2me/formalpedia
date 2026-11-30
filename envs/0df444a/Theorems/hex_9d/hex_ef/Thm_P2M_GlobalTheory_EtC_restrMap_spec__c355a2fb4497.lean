-- Prove2me | Theorems.hex_9d.hex_ef.Thm_P2M_GlobalTheory_EtC_restrMap_spec__c355a2fb4497
-- name    : P2M_GlobalTheory_EtC_restrMap_spec__c355a2fb4497
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:02:42.72417+00:00
-- url     : https://prove2.me/theorems/9def1901-1cff-57e9-b6fc-9a537358f60e
-- title:
--   P2 M Global Theory Et C restr Map spec  c355a2fb4497: P2 M Global Theory Et C restr Map spec  c355a2fb4497
-- statement:
--   The P2 M Global Theory Et C restr Map spec  c355a2fb4497 construction uses the P2 M Global Theory Et C restr Map spec  c355a2fb4497 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictScalarsResolutionMapAugmentationSpec.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictScalarsResolutionMapAugmentationSpec.lean#L48-L50

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrPreservesHomology
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_62.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendChainMapAlongQuasiIsoKInjectiveStatement
import Definitions.hex_ce.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionMapAugmentationSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem P2M_GlobalTheory_EtC_restrMap_spec__c355a2fb4497 : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (F : Shv S) (U : Scheme.{0}) (a : Sec F U), (restrMap φ F).app U 0 (Sec.map (resι S F) a) = Sec.map (resι R ((restr φ).obj F)) (show Sec ((restr φ).obj F) U from a) := by sorry

alias «GlobalTheory».«EtC».«restrMap_spec'» := P2M_GlobalTheory_EtC_restrMap_spec__c355a2fb4497
