-- Prove2me | Theorems.hex_87.hex_3d.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_opP_apply
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.opP_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:45:18.728664+00:00
-- url     : https://prove2.me/theorems/873ddfe4-598f-5a9b-8a5f-78c4a0a797e0
-- title:
--   Word Ind Pf: op P apply
-- statement:
--   The Word Ind Pf construction uses the op P apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L99-L101

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_89.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordActionLetterSiteApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
set_option linter.unusedSimpArgs false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.opP_apply (κ : ℂ) (f : V1 E) {τ : ℂ} (hτ : τ ≠ 0) :
    (opP κ f).1 τ = τ • PBP.dz f.1 τ + κ • f.1 τ := by sorry
