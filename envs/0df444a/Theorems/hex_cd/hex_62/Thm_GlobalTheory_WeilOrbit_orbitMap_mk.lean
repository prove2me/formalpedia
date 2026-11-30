-- Prove2me | Theorems.hex_cd.hex_62.Thm_GlobalTheory_WeilOrbit_orbitMap_mk
-- name    : GlobalTheory.WeilOrbit.orbitMap_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:41:25.686919+00:00
-- url     : https://prove2.me/theorems/cd62c035-44ad-441c-8caa-779e3a7fe7e9
-- title:
--   Weil Orbit: orbit Map mk
-- statement:
--   The Weil Orbit construction uses the orbit Map mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeilIntegrationFormulaOrbit.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeilIntegrationFormulaOrbit.lean#L51-L52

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

theorem GlobalTheory.WeilOrbit.orbitMap_mk {G X : Type} [Group G] [MulAction G X] (x0 : X) (g : G) :
    orbitMap G x0 (g : G ⧸ MulAction.stabilizer G x0) = g • x0 := by sorry
