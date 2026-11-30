-- Prove2me | Theorems.hex_68.hex_00.Thm_GlobalTheory_FlagPoly_WallDiv_prime_sub
-- name    : GlobalTheory.FlagPoly.WallDiv.prime_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:46.333971+00:00
-- url     : https://prove2.me/theorems/680073b7-163c-49ab-a001-90e4e90deaf3
-- title:
--   Wall Div: prime sub
-- statement:
--   The Wall Div construction uses the prime sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingOnWallsDivisible.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingOnWallsDivisible.lean#L42-L49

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

theorem GlobalTheory.FlagPoly.WallDiv.prime_sub {a b : σ} (hab : a ≠ b) : Prime (X a - X b : MvPolynomial σ ℝ) := by sorry
