-- Prove2me | Theorems.hex_9a.hex_65.Thm_GlobalTheory_GoodDepth_ConjPkg_place_bound
-- name    : GlobalTheory.GoodDepth.ConjPkg.place_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:50:03.418479+00:00
-- url     : https://prove2.me/theorems/9a65ba35-ff5d-5c02-9987-245f437ff556
-- title:
--   Conj Pkg: place bound
-- statement:
--   The Conj Pkg construction uses the place bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ComplexConjFrobeniusDepthContentBoundProof.lean#L42-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ComplexConjFrobeniusDepthContentBoundProof.lean#L42-L97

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

theorem GlobalTheory.GoodDepth.ConjPkg.place_bound (l n m S y u : ℕ) (hl : 5 ≤ l) (hn : 1 ≤ n) (hu : u ≤ (l + 1) * S) :
    RF.blockBd l n m 1 y + RF.chBd l n m u ≤
      Formalism.IncomingBounds.rho l * n * (((l + 1) * y + u : ℕ) : ℝ) + 4 * m * (((l + 1) * y + u : ℕ) : ℝ) / l +
        (n * (Real.logb l n + 1) + 2 * n * S) := by sorry
