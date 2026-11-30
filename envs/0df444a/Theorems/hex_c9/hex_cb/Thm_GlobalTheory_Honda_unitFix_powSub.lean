-- Prove2me | Theorems.hex_c9.hex_cb.Thm_GlobalTheory_Honda_unitFix_powSub
-- name    : GlobalTheory.Honda.unitFix_powSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:54:26.522079+00:00
-- url     : https://prove2.me/theorems/c9cb8b2a-2ae8-4dca-a0d2-659dc388c36f
-- title:
--   Honda: unit Fix pow Sub
-- statement:
--   The Honda construction uses the unit Fix pow Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitSolutionTwistedFrobeniusSquare.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitSolutionTwistedFrobeniusSquare.lean#L10-L18

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_29.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormPowSubPowLtOne
import Definitions.hex_51.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitSolutionTwistedFrobeniusSquare
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Honda

theorem GlobalTheory.Honda.unitFix_powSub {K : Type} [NormedField K] [IsUltrametricDist K] (a b : K) (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ < 1) : ∀ n : ℕ, ‖a ^ n - b ^ n‖ < 1 := by sorry
