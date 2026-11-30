-- Prove2me | Theorems.hex_c4.hex_df.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_eq_X_mul_shift
-- name    : Formalism.MainNotions.N.Ln34.UniversalLiftFrames.eq_X_mul_shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:31:42.033556+00:00
-- url     : https://prove2.me/theorems/c4df329f-8663-5b8c-b044-9b1bed428d7d
-- title:
--   Universal Lift Frames: eq X mul shift
-- statement:
--   The Universal Lift Frames construction uses the eq X mul shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LevConstOfEv.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LevConstOfEv.lean#L13-L18

import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_c1.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LevConstOfEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalLiftFrames
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 PowerSeries
variable {LL : Type*} [Field LL]

theorem Formalism.MainNotions.N.Ln34.UniversalLiftFrames.eq_X_mul_shift (f : PowerSeries LL) (h0 : constantCoeff f = 0) :
    f = X * mk (fun k => coeff (k + 1) f) := by sorry
