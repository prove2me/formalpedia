-- Prove2me | Theorems.hex_55.hex_d6.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_dz_family_smooth
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.dz_family_smooth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:07:48.717485+00:00
-- url     : https://prove2.me/theorems/55d62867-8f0c-524b-8651-d249afa44168
-- title:
--   Word Ind Pf: dz family smooth
-- statement:
--   The Word Ind Pf construction uses the dz family smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/DzFamilySmooth.lean#L43-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/DzFamilySmooth.lean#L43-L66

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

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.dz_family_smooth {U : Set (ℂ × (Fin j → Fin j → ℂ))} (hU : IsOpen U) {F : ℂ → Matrix (Fin j) (Fin j) ℂ → E}
    (hF : ContDiffOn ℝ ∞ (fun q : ℂ × (Fin j → Fin j → ℂ) => F q.1 (Matrix.of q.2)) U) :
    ContDiffOn ℝ ∞ (fun q : ℂ × (Fin j → Fin j → ℂ) => PBP.dz (fun τ => F τ (Matrix.of q.2)) q.1) U ∧
      ContDiffOn ℝ ∞ (fun q : ℂ × (Fin j → Fin j → ℂ) => PBP.dzb (fun τ => F τ (Matrix.of q.2)) q.1) U := by sorry
