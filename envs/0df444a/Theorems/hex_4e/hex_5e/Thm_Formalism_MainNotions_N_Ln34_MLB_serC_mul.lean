-- Prove2me | Theorems.hex_4e.hex_5e.Thm_Formalism_MainNotions_N_Ln34_MLB_serC_mul
-- name    : Formalism.MainNotions.N.Ln34.MLB.serC_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:03:58.723139+00:00
-- url     : https://prove2.me/theorems/4e5e4695-3423-5046-b407-5d43a0dfc49d
-- title:
--   MLB: ser C mul
-- statement:
--   The MLB construction uses the ser C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfB.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfB.lean#L10-L27

import Definitions.hex_08.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfA
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_6b.hex_ba.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MLB
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct

theorem Formalism.MainNotions.N.Ln34.MLB.serC_mul {LL V' : Type} [Field LL] [AddCommGroup V'] [Module LL V'] (f g : PowerSeries LL)
    (d : V') (i : ℤ) :
    serC (f * g) d i = ∑ k ∈ Finset.range (i.toNat + 1), PowerSeries.coeff k f • serC g d (i - k) := by sorry
