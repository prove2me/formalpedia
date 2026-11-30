-- Prove2me | Theorems.hex_64.hex_e3.Thm_GlobalTheory_GoodDepth_Zero_monAl_le_first
-- name    : GlobalTheory.GoodDepth.Zero.monAl_le_first
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:44:44.162961+00:00
-- url     : https://prove2.me/theorems/64e3dc0e-df82-537d-97fd-44499408714b
-- title:
--   Zero: mon Al le first
-- statement:
--   The Zero construction uses the mon Al le first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LargePrimePackagesDepthNonpos.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LargePrimePackagesDepthNonpos.lean#L26-L32

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCutIntoBoundedGroupsFinset
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_1c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LargePrimePackagesDepthNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV
open scoped BigOperators
open GlobalTheory GlobalTheory.GoodDepth GlobalTheory.GoodDepth.Zero

theorem GlobalTheory.GoodDepth.Zero.monAl_le_first (K rk : ℕ) (e : ℕ → ℕ) (ρ : ℕ) :
    monAl K rk e ρ ≤ ∑ k ∈ Finset.Icc 1 K, e k := by sorry
