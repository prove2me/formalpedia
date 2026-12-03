-- Prove2me | Theorems.hex_53.hex_eb.Thm_P2M_Formalism_BasicNotions_Examples__natCard_Psi_47af4cd12702
-- name    : P2M_Formalism_BasicNotions_Examples__natCard_Psi_47af4cd12702
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:59:51.969669+00:00
-- url     : https://prove2.me/theorems/53eb42e5-a055-5116-b3ca-7754f3f77597
-- title:
--   P2 M Formalism Basic Notions Examples  nat Card Psi 47af4cd12702: P2 M Formalism Basic Notions Examples  nat Card Psi 47af4cd12702
-- statement:
--   The P2 M Formalism Basic Notions Examples  nat Card Psi 47af4cd12702 construction uses the P2 M Formalism Basic Notions Examples  nat Card Psi 47af4cd12702 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleLayerExistsGenerators.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleLayerExistsGenerators.lean#L21-L21

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_84.hex_11.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Primes
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Theorems.hex_ff.hex_c8.Thm_Formalism_HC_Frame_natCard_Psi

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

theorem P2M_Formalism_BasicNotions_Examples__natCard_Psi_47af4cd12702 (φ : Formalism.HC.Frame) : Nat.card ↥(φ.Psi) = 2 * φ.ord := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«natCard_Psi» := P2M_Formalism_BasicNotions_Examples__natCard_Psi_47af4cd12702
