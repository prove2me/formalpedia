-- Prove2me | Theorems.hex_94.hex_56.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_linM
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.linM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:07:33.67913+00:00
-- url     : https://prove2.me/theorems/9456f4ae-f523-5784-941c-be60d71d3abb
-- title:
--   Word Ind Pf: lin M
-- statement:
--   The Word Ind Pf construction uses the lin M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/DzFamilySmooth.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/DzFamilySmooth.lean#L77-L80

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
variable {X : Type} (A : (X → E) →ₗ[ℂ] (X → E))

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.linM (a b c : ℂ) (u v w : X → E) :
    A (fun Z => a • u Z - b • v Z - c • w Z) = a • A u - b • A v - c • A w := by sorry
