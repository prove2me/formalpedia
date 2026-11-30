-- Prove2me | Theorems.hex_4a.hex_c1.Thm_P2M_GlobalTheory_FlagPoly_WallDiv_sub_ne_zero__66ad44dd2481
-- name    : P2M_GlobalTheory_FlagPoly_WallDiv_sub_ne_zero__66ad44dd2481
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:38:39.70241+00:00
-- url     : https://prove2.me/theorems/4ac13833-4d1d-4a7e-b2ed-e8673a6e020f
-- title:
--   P2 M Global Theory Flag Poly Wall Div sub ne zero  66ad44dd2481: P2 M Global Theory Flag Poly Wall Div sub ne zero  66ad44dd2481
-- statement:
--   The P2 M Global Theory Flag Poly Wall Div sub ne zero  66ad44dd2481 construction uses the P2 M Global Theory Flag Poly Wall Div sub ne zero  66ad44dd2481 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingOnWallsDivisible.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingOnWallsDivisible.lean#L39-L40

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
variable {σ : Type} [DecidableEq σ]

theorem P2M_GlobalTheory_FlagPoly_WallDiv_sub_ne_zero__66ad44dd2481 {a b : σ} (hab : a ≠ b) : (X a - X b : MvPolynomial σ ℝ) ≠ 0 := by sorry

alias «GlobalTheory».«FlagPoly».«WallDiv».«sub_ne_zero'» := P2M_GlobalTheory_FlagPoly_WallDiv_sub_ne_zero__66ad44dd2481
