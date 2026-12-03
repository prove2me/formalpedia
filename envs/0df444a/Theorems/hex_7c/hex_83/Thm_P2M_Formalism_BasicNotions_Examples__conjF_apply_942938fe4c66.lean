-- Prove2me | Theorems.hex_7c.hex_83.Thm_P2M_Formalism_BasicNotions_Examples__conjF_apply_942938fe4c66
-- name    : P2M_Formalism_BasicNotions_Examples__conjF_apply_942938fe4c66
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:59:50.766171+00:00
-- url     : https://prove2.me/theorems/7c838e63-d925-55f3-9cda-aea5116ffa1a
-- title:
--   P2 M Formalism Basic Notions Examples  conj F apply 942938fe4c66: P2 M Formalism Basic Notions Examples  conj F apply 942938fe4c66
-- statement:
--   The P2 M Formalism Basic Notions Examples  conj F apply 942938fe4c66 construction uses the P2 M Formalism Basic Notions Examples  conj F apply 942938fe4c66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleLayerExistsGenerators.lean#L85-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleLayerExistsGenerators.lean#L85-L85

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
variable {R : Ranks} (H : Host R)

theorem P2M_Formalism_BasicNotions_Examples__conjF_apply_942938fe4c66 (x : H.E) : conjF H x = H.conj x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«conjF_apply» := P2M_Formalism_BasicNotions_Examples__conjF_apply_942938fe4c66
