-- Prove2me | Theorems.hex_8b.hex_5b.Thm_GlobalTheory_T_restrictScalarsResolutionMap_augmentation_spec
-- name    : GlobalTheory.T.restrictScalarsResolutionMap_augmentation_spec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T23:04:23.4368+00:00
-- url     : https://prove2.me/theorems/8b5b31a4-4661-5b71-8d45-51f4365850d0
-- title:
--   T: restrict Scalars Resolution Map augmentation spec
-- statement:
--   The T construction uses the restrict Scalars Resolution Map augmentation spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictScalarsResolutionMapAugmentationSpecStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictScalarsResolutionMapAugmentationSpecStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ce.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionMapAugmentationSpec
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_db.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionMapAugmentationSpecStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.restrictScalarsResolutionMap_augmentation_spec : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (F : Shv S) (U : Scheme.{0}) (a : Sec F U), (restrMap φ F).app U 0 (Sec.map (resι S F) a) = Sec.map (resι R ((restr φ).obj F)) (show Sec ((restr φ).obj F) U from a) := by sorry
