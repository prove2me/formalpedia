-- Prove2me | Theorems.hex_b1.hex_9d.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_pi_isUnit
-- name    : Formalism.MainNotions.N.Ln34.ModelFPf.pi_isUnit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:40:40.26015+00:00
-- url     : https://prove2.me/theorems/b19d9019-1cb1-4db2-a451-b37b74995aa3
-- title:
--   Model FPf: pi is Unit
-- statement:
--   The Model FPf construction uses the pi is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfG.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfG.lean#L11-L14

import Definitions.hex_d8.hex_2e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfF
import Definitions.hex_2d.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_NinLamPf
import Definitions.hex_6a.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdCondition
import Definitions.hex_4c.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ModelFPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 TensorProduct

theorem Formalism.MainNotions.N.Ln34.ModelFPf.pi_isUnit {ι : Type} {R : ι → Type} [∀ i, Monoid (R i)] (f : ∀ i, R i)
    (h : ∀ i, IsUnit (f i)) : IsUnit f := by sorry
