-- Prove2me | Theorems.hex_79.hex_6f.Thm_GlobalTheory_EtC_yoneda_map_isLocallySurjective_of_etale_surjective
-- name    : GlobalTheory.EtC.yoneda_map_isLocallySurjective_of_etale_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:24:43.607476+00:00
-- url     : https://prove2.me/theorems/796f7ded-7d1c-57c2-9332-eaae882536e1
-- title:
--   Et C: yoneda map is Locally Surjective of etale surjective
-- statement:
--   The Et C construction uses the yoneda map is Locally Surjective of etale surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallySurjectiveEtaleSectionBaseChange.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallySurjectiveEtaleSectionBaseChange.lean#L8-L17

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_df.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallySurjectiveEtaleSectionBaseChange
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

theorem GlobalTheory.EtC.yoneda_map_isLocallySurjective_of_etale_surjective (Y X : Scheme.{0}) (f : Y ⟶ X)
    (hf : Etale f) (hs : Surjective f) :
    Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} (yoneda.map f) := by sorry
