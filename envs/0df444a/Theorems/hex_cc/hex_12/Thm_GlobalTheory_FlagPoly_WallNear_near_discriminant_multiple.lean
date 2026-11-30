-- Prove2me | Theorems.hex_cc.hex_12.Thm_GlobalTheory_FlagPoly_WallNear_near_discriminant_multiple
-- name    : GlobalTheory.FlagPoly.WallNear.near_discriminant_multiple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:09:50.393316+00:00
-- url     : https://prove2.me/theorems/cc12e2b5-a8ff-43ee-9f5c-2f488883b246
-- title:
--   Wall Near: near discriminant multiple
-- statement:
--   The Wall Near construction uses the near discriminant multiple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallOnWallsNearDiscriminant.lean#L146-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallOnWallsNearDiscriminant.lean#L146-L174

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_30.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisibleStatement
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
import Definitions.hex_17.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOnWallsNearDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallNear
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagPoly.WallNear.near_discriminant_multiple : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ), 1 ≤ j → j < N → ∃ C : ℝ, 0 < C ∧ ∀ (P : Pol ι N) (e : ℝ), 0 ≤ e → P.IsHomogeneous (dimFl ι N + 1) → AntiL j P → (∀ τ, ∀ lam ∈ wallSet (N := N) j τ (1 / (4 * (N : ℝ))), |ev lam P| ≤ e) → ∃ al be : ι → ℝ, CoefLe (P - delPol ι N * invForm j al be) (C * e) := by sorry
