-- Prove2me | Theorems.hex_b6.hex_dd.Thm_GlobalTheory_FlagPoly_WallDiv_delPol_dvd
-- name    : GlobalTheory.FlagPoly.WallDiv.delPol_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:41:30.102231+00:00
-- url     : https://prove2.me/theorems/b6ddf2be-34d8-4d6f-8ad9-2c74029f465f
-- title:
--   Wall Div: del Pol dvd
-- statement:
--   The Wall Div construction uses the del Pol dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingOnWallsDivisible.lean#L114-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingOnWallsDivisible.lean#L114-L137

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

theorem GlobalTheory.FlagPoly.WallDiv.delPol_dvd {P : Pol ι N}
    (h : ∀ (τ : ι) (a b : Fin N), a < b → (X (τ, a) - X (τ, b) : Pol ι N) ∣ P) : delPol ι N ∣ P := by sorry
