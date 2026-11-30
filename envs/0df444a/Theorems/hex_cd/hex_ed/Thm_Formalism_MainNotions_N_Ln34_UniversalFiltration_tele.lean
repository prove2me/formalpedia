-- Prove2me | Theorems.hex_cd.hex_ed.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_tele
-- name    : Formalism.MainNotions.N.Ln34.UniversalFiltration.tele
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:08:38.073784+00:00
-- url     : https://prove2.me/theorems/cded98d6-0de7-427c-a64b-f08d6eefd0fe
-- title:
--   Universal Filtration: tele
-- statement:
--   The Universal Filtration construction uses the tele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrMultVOfNotJump.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrMultVOfNotJump.lean#L11-L23

import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_fe.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrMultVOfNotJump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalFiltration
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct

theorem Formalism.MainNotions.N.Ln34.UniversalFiltration.tele (f : ℤ → ℤ) (m : ℤ) (d : ℕ) :
    ∑ a ∈ Finset.Ico m (m + d), (f a - f (a + 1)) = f m - f (m + d) := by sorry
