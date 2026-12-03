-- Prove2me | Theorems.hex_7f.hex_1f.Thm_P2M_Formalism_BasicNotions_Examples__T_norm0_497428c325d5
-- name    : P2M_Formalism_BasicNotions_Examples__T_norm0_497428c325d5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:00:11.097226+00:00
-- url     : https://prove2.me/theorems/7f1fe830-c891-5adf-98a1-867d52a03522
-- title:
--   P2 M Formalism Basic Notions Examples  T norm0 497428c325d5: P2 M Formalism Basic Notions Examples  T norm0 497428c325d5
-- statement:
--   The P2 M Formalism Basic Notions Examples  T norm0 497428c325d5 construction uses the P2 M Formalism Basic Notions Examples  T norm0 497428c325d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleLayerExistsGenerators.lean#L328-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleLayerExistsGenerators.lean#L328-L331

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_84.hex_11.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Primes
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open scoped Pointwise
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂

theorem P2M_Formalism_BasicNotions_Examples__T_norm0_497428c325d5 : ∃ π : 𝓞 H0.E, (π : H0.E) ∈ H0.K ∧
    (π : H0.E) * H0.conj (π : H0.E) = (T0 : H0.E) ∧
    (π - 1) ∈ Ideal.span {((H0.QS * H0.q * H0.d * (H0.g 0 * H0.g 1) ^ 2 : ℕ) : 𝓞 H0.E)} := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«T_norm0» := P2M_Formalism_BasicNotions_Examples__T_norm0_497428c325d5
