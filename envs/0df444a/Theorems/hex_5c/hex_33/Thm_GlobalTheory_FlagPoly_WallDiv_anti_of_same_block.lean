-- Prove2me | Theorems.hex_5c.hex_33.Thm_GlobalTheory_FlagPoly_WallDiv_anti_of_same_block
-- name    : GlobalTheory.FlagPoly.WallDiv.anti_of_same_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:40:36.103746+00:00
-- url     : https://prove2.me/theorems/5c3370ed-bcba-4826-a124-3ff7da4156b4
-- title:
--   Wall Div: anti of same block
-- statement:
--   The Wall Div construction uses the anti of same block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingOnWallsDivisible.lean#L73-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingOnWallsDivisible.lean#L73-L87

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallDiv
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagPoly.WallDiv.anti_of_same_block {j : ℕ} {P : Pol ι N} (hP : AntiL j P) (τ : ι) (a : Fin N) :
    ∀ (k : ℕ) (b : Fin N), (b : ℕ) = a + k + 1 → ¬ ((a : ℕ) < j ∧ j ≤ (b : ℕ)) →
      rename (swapAt τ a b) P = -P := by sorry
