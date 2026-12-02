-- Prove2me | Theorems.hex_c2.hex_9f.Thm_Formalism_MainNotions_N_Ln34_u3mixlink_pf
-- name    : Formalism.MainNotions.N.Ln34.u3mixlink_pf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:47:19.886384+00:00
-- url     : https://prove2.me/theorems/c29f638d-8ca3-58f2-b265-58a6568e4a64
-- title:
--   Ln34: u3mixlink pf
-- statement:
--   The Ln34 construction uses the u3mixlink pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U3mixlinkPf.lean#L17-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U3mixlinkPf.lean#L17-L104

import Definitions.hex_ec.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionOfModels
import Definitions.hex_12.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_MixLocal
import Definitions.hex_d8.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_WLocal
import Definitions.hex_a9.hex_29.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_KapPiPf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses
import Definitions.hex_8d.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfC
import Definitions.hex_3a.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3mixlinkPf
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules Formalism.MainNotions.N.Ln34.DescentValuation
set_option maxHeartbeats 1000000

theorem Formalism.MainNotions.N.Ln34.u3mixlink_pf : MixedSlotOfModels := by sorry
