-- Prove2me | Theorems.hex_83.hex_d6.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_wordIndOfParts_of
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.wordIndOfParts_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:23:00.041088+00:00
-- url     : https://prove2.me/theorems/83d6f302-df0f-5c5c-ba62-9320bc1aae0f
-- title:
--   Word Ind Pf: word Ind Of Parts of
-- statement:
--   The Word Ind Pf construction uses the word Ind Of Parts of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/BasePointSmoothAndMem.lean#L142-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/BasePointSmoothAndMem.lean#L142-L150

import Definitions.hex_77.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_DzFamilySmooth
import Definitions.hex_e4.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_BasePointSmoothAndMem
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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.wordIndOfParts_of (hX : BasePointSmoothAndMem) : WordIndOfParts := by sorry
