-- Prove2me | Theorems.hex_4b.hex_0e.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_paramComm_local
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.paramComm_local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:07:17.700613+00:00
-- url     : https://prove2.me/theorems/4b0e8021-fc60-573a-8193-472e52bcb329
-- title:
--   Word Ind Pf: param Comm local
-- statement:
--   The Word Ind Pf construction uses the param Comm local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/DzFamilySmooth.lean#L13-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/DzFamilySmooth.lean#L13-L41

import Definitions.hex_89.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordActionLetterSiteApply
import Definitions.hex_77.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_DzFamilySmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.paramComm_local {A : (Matrix (Fin j) (Fin j) ℂ → E) →ₗ[ℂ] (Matrix (Fin j) (Fin j) ℂ → E)} (hA : ParamComm A) {W : Set (Fin j → Fin j → ℂ)} (hW : IsOpen W)
    (hWd : W ⊆ {Z | (Matrix.of Z).det ≠ 0}) {f g : Matrix (Fin j) (Fin j) ℂ → E} (hfg : ∀ Z ∈ W, f (Matrix.of Z) = g (Matrix.of Z)) :
    ∀ Z ∈ W, A f (Matrix.of Z) = A g (Matrix.of Z) := by sorry
