-- Prove2me | Theorems.hex_8c.hex_d7.Thm_GlobalTheory_FlagPoly_WallDiv_sub_dvd_of_anti
-- name    : GlobalTheory.FlagPoly.WallDiv.sub_dvd_of_anti
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:35.108406+00:00
-- url     : https://prove2.me/theorems/8cd7baf7-f9fa-45e8-8a64-f3837ac6bbf0
-- title:
--   Wall Div: sub dvd of anti
-- statement:
--   The Wall Div construction uses the sub dvd of anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingOnWallsDivisible.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingOnWallsDivisible.lean#L51-L57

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

theorem GlobalTheory.FlagPoly.WallDiv.sub_dvd_of_anti {a b : σ} (hab : a ≠ b) (s : σ → σ)
    (hs : Function.update id a b ∘ s = Function.update id a b) (P : MvPolynomial σ ℝ)
    (hP : rename s P = -P) : (X a - X b : MvPolynomial σ ℝ) ∣ P := by sorry
