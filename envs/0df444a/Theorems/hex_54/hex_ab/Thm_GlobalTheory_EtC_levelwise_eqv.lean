-- Prove2me | Theorems.hex_54.hex_ab.Thm_GlobalTheory_EtC_levelwise_eqv
-- name    : GlobalTheory.EtC.levelwise_eqv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:38:47.924767+00:00
-- url     : https://prove2.me/theorems/54ab5d84-c272-4bc7-b5cf-318405b47d31
-- title:
--   Et C: levelwise eqv
-- statement:
--   The Et C construction uses the levelwise eqv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelwiseEquivalenceIsEquivalence.lean#L40-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelwiseEquivalenceIsEquivalence.lean#L40-L70

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ef.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsBasicStatement
import Definitions.hex_e5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNaturalHomotopyEquivChainsConstantPresheafStatement
import Definitions.hex_cf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfTermwiseBijectStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_e6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorialStatement
import Definitions.hex_2b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelwiseEquivalenceIsEquivalence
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
open GlobalTheory.EtC.LevelCmp

theorem GlobalTheory.EtC.levelwise_eqv : GlobalTheory.EtC.A3 := by sorry
