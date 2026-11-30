-- Prove2me | Theorems.hex_b5.hex_49.Thm_GlobalTheory_SphereMeanNull_blockSphereProb_zeroSet_eq_zero
-- name    : GlobalTheory.SphereMeanNull.blockSphereProb_zeroSet_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T20:20:31.2498+00:00
-- url     : https://prove2.me/theorems/b549ddcd-55a7-4fe3-a69f-c2c35c812561
-- title:
--   Sphere Mean Null: block Sphere Prob zero Set eq zero
-- statement:
--   The Sphere Mean Null construction uses the block Sphere Prob zero Set eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockSphereProbZeroSetEqZero.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockSphereProbZeroSetEqZero.lean#L32-L39

import Mathlib
import Definitions.hex_3a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFirstCoords
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_ee.hex_be.Def_ReciprocityTheory_SemistableReduction_SJCoreA
import Definitions.hex_4f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereProbZeroSetEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.SphereMeanDrop
noncomputable section
open GlobalTheory GlobalTheory.SphereMeanNull

theorem GlobalTheory.SphereMeanNull.blockSphereProb_zeroSet_eq_zero : ∀ (B n : ℕ) (a : Fin B → ℕ)
    (g : MvPolynomial (Fin B × Fin n) ℂ), 0 < n → g ≠ 0 → IsMultiHomogeneous a g →
    blockSphereProb B n {z | eval (blockPoint z) g = 0} = 0 := by sorry
