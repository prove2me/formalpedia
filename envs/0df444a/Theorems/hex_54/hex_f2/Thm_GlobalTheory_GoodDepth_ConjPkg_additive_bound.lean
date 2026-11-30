-- Prove2me | Theorems.hex_54.hex_f2.Thm_GlobalTheory_GoodDepth_ConjPkg_additive_bound
-- name    : GlobalTheory.GoodDepth.ConjPkg.additive_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:50:01.414918+00:00
-- url     : https://prove2.me/theorems/54f2f0b4-6d17-57f7-ab50-7d0e130d174f
-- title:
--   Conj Pkg: additive bound
-- statement:
--   The Conj Pkg construction uses the additive bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ComplexConjFrobeniusDepthContentBoundProof.lean#L99-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ComplexConjFrobeniusDepthContentBoundProof.lean#L99-L123

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_c6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexConjFrobeniusDepthContentBoundProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open scoped BigOperators
open GlobalTheory GlobalTheory.GoodDepth GlobalTheory.GoodDepth.ConjPkg

theorem GlobalTheory.GoodDepth.ConjPkg.additive_bound (l n : ℕ) (hl : 5 ≤ l) (hn : 3 ≤ n) :
    (n : ℝ) * (Real.logb l n + 1) + 2 * n * (S0 l 1 n : ℝ) ≤ 900 * ((n : ℝ) ^ 3 * Real.log ((n : ℝ) + 1)) := by sorry
