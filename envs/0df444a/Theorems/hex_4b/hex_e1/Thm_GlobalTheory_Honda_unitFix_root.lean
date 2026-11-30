-- Prove2me | Theorems.hex_4b.hex_e1.Thm_GlobalTheory_Honda_unitFix_root
-- name    : GlobalTheory.Honda.unitFix_root
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:44:15.67085+00:00
-- url     : https://prove2.me/theorems/4be1ae9b-525f-404f-a838-b2712e768ee8
-- title:
--   Honda: unit Fix root
-- statement:
--   The Honda construction uses the unit Fix root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitSolutionTwistedFrobeniusSquare.lean#L35-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitSolutionTwistedFrobeniusSquare.lean#L35-L60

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

theorem GlobalTheory.Honda.unitFix_root {K : Type} [NormedField K] [IsUltrametricDist K] (hR : ResAlg K) (m : ℕ) (hm : 2 ≤ m)
    (a b : K) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ∃ y : K, ‖y‖ ≤ 1 ∧ ‖y ^ m - a * y - b‖ < 1 := by sorry
