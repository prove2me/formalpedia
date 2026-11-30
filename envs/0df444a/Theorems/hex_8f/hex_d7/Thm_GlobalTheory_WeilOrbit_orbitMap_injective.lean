-- Prove2me | Theorems.hex_8f.hex_d7.Thm_GlobalTheory_WeilOrbit_orbitMap_injective
-- name    : GlobalTheory.WeilOrbit.orbitMap_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:42:46.966085+00:00
-- url     : https://prove2.me/theorems/8fd79ca7-45f6-467c-a177-880a81d94f92
-- title:
--   Weil Orbit: orbit Map injective
-- statement:
--   The Weil Orbit construction uses the orbit Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeilIntegrationFormulaOrbit.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeilIntegrationFormulaOrbit.lean#L54-L56

import Mathlib
import Definitions.hex_49.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueHaarOfInvariantRadonOnCosets
import Definitions.hex_c4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegrationFormulaOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.WeilOrbit

theorem GlobalTheory.WeilOrbit.orbitMap_injective {G X : Type} [Group G] [MulAction G X] (x0 : X) :
    Function.Injective (orbitMap G x0) := by sorry
