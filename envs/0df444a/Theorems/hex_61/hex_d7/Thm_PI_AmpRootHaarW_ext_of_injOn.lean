-- Prove2me | Theorems.hex_61.hex_d7.Thm_PI_AmpRootHaarW_ext_of_injOn
-- name    : PI.AmpRootHaarW.ext_of_injOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:10:11.054123+00:00
-- url     : https://prove2.me/theorems/61d70844-1cb2-57c8-b35d-6669b0b98e05
-- title:
--   Amp Root Haar W: ext of inj On
-- statement:
--   The Amp Root Haar W construction uses the ext of inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/RootHaarMain.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/RootHaarMain.lean#L13-L33

import Definitions.hex_2c.hex_72.Def_Formalism_PeriodIntegrals_AmpRootH
import Definitions.hex_4b.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_ContinuousGS
import Definitions.hex_f2.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_RootHaarMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW

theorem PI.AmpRootHaarW.ext_of_injOn {α β : Type*} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [T2Space β] [MeasurableSpace β] [BorelSpace β] {f : α → β} {S : Set α}
    (hS : MeasurableSet S) (hf : Continuous f) (hinj : Set.InjOn f S) {μ ν : Measure α}
    (hμ : μ Sᶜ = 0) (hν : ν Sᶜ = 0) (h : μ.map f = ν.map f) : μ = ν := by sorry
