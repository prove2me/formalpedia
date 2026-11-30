-- Prove2me | Theorems.hex_97.hex_3a.Thm_Formalism_MainNotions_N_Ln34_framepf_hyp_cc_subst
-- name    : Formalism.MainNotions.N.Ln34.framepf_hyp_cc_subst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:08:38.384461+00:00
-- url     : https://prove2.me/theorems/973aee53-2cfb-5a2a-bb80-338bd9a04cf4
-- title:
--   Ln34: framepf hyp cc subst
-- statement:
--   The Ln34 construction uses the framepf hyp cc subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfHyp.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfHyp.lean#L11-L18

import Definitions.hex_4e.hex_f4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfDict
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_6a.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdCondition
import Definitions.hex_e1.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules

theorem Formalism.MainNotions.N.Ln34.framepf_hyp_cc_subst {O : Type} [CommRing O] (p F : PowerSeries O)
    (hp : PowerSeries.constantCoeff p = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst p F) = PowerSeries.constantCoeff F := by sorry
