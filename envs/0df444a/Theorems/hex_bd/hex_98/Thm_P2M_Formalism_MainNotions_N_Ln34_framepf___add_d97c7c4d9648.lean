-- Prove2me | Theorems.hex_bd.hex_98.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf___add_d97c7c4d9648
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf___add_d97c7c4d9648
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:58:11.474528+00:00
-- url     : https://prove2.me/theorems/bd982e94-266b-5fed-a9b9-f316b2072904
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf   add d97c7c4d9648: P2 M Formalism Main Notions N Ln34 framepf   add d97c7c4d9648
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf   add d97c7c4d9648 construction uses the P2 M Formalism Main Notions N Ln34 framepf   add d97c7c4d9648 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfDict.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfDict.lean#L30-L36

import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_82.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfA
import Definitions.hex_4e.hex_f4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfDict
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
variable {O : Type} [CommRing O] {n : ℕ}
variable (π' : LetA O n) (i : ZMod n) (hπ0 : PowerSeries.constantCoeff (π' i) = 0)
include hπ0

theorem P2M_Formalism_MainNotions_N_Ln34_framepf___add_d97c7c4d9648 (g h : PowerSeries O) :
    framepf_ι π' i (g + h) = framepf_ι π' i g + framepf_ι π' i h := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_ι_add» := P2M_Formalism_MainNotions_N_Ln34_framepf___add_d97c7c4d9648
