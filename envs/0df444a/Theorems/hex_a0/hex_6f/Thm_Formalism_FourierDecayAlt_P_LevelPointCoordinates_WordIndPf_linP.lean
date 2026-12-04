-- Prove2me | Theorems.hex_a0.hex_6f.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_linP
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.linP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:07:54.145803+00:00
-- url     : https://prove2.me/theorems/a06f07a7-c806-50f9-8efa-508f72da1b17
-- title:
--   Word Ind Pf: lin P
-- statement:
--   The Word Ind Pf construction uses the lin P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/DzFamilySmooth.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/DzFamilySmooth.lean#L72-L75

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

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.linP (a b c : ℂ) (u v w : X → E) :
    A (fun Z => a • u Z + b • v Z - c • w Z) = a • A u + b • A v - c • A w := by sorry
