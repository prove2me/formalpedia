-- Prove2me | Theorems.hex_a3.hex_ad.Thm_GlobalTheory_EtC_chains_cechAug_quasiIso_of_smooth
-- name    : GlobalTheory.EtC.chains_cechAug_quasiIso_of_smooth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:41:23.256404+00:00
-- url     : https://prove2.me/theorems/a3ad9c30-f01d-5455-a2e5-461acd439b1e
-- title:
--   Et C: chains cech Aug quasi Iso of smooth
-- statement:
--   The Et C construction uses the chains cech Aug quasi Iso of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsCechNerveQuasiIsoOfSmoothSurjective.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsCechNerveQuasiIsoOfSmoothSurjective.lean#L9-L11

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoCechNerveChainsOfEtaleLocallySurjectiveStatement
import Definitions.hex_df.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSurjectiveEtaleLocallyHasSectionsStatement
import Definitions.hex_14.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsCechNerveQuasiIsoOfSmoothSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.chains_cechAug_quasiIso_of_smooth (R : Type) [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X)
    [Smooth f] [Surjective f] : QuasiIso ((chains R).map (cechAug f)) := by sorry
