-- Prove2me | Theorems.hex_d2.hex_39.Thm_Gp91_GlobalTheory_KapBes_smMap_sum
-- name    : Gp91.GlobalTheory.KapBes.smMap_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T02:55:59.586071+00:00
-- url     : https://prove2.me/theorems/d23907fb-3580-5d57-be44-776b945914cc
-- title:
--   Kap Bes: sm Map sum
-- statement:
--   The Kap Bes construction uses the sm Map sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselSumDecomposition.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselSumDecomposition.lean#L49-L58

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a2.hex_1d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_SmoothMapsClosureStatement
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_f5.hex_ca.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselSumDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory Gp91.GlobalTheory.KapBes
variable {k r : ℕ}

theorem Gp91.GlobalTheory.KapBes.smMap_sum {R R' : Rep k r}
    (hl : ∀ (T T' : R.H → R'.H) (a : ℂ), SmMap R R' T → SmMap R R' T' → SmMap R R' (fun v => a • T v + T' v))
    {ι : Type} (s : Finset ι) (a : ι → ℂ) (T : ι → R.H → R'.H) (hT : ∀ i, SmMap R R' (T i)) :
    SmMap R R' (fun v => ∑ i ∈ s, a i • T i v) := by sorry
