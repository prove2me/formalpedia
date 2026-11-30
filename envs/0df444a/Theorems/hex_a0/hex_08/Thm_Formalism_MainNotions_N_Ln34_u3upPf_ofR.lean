-- Prove2me | Theorems.hex_a0.hex_08.Thm_Formalism_MainNotions_N_Ln34_u3upPf_ofR
-- name    : Formalism.MainNotions.N.Ln34.u3upPf_ofR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:55:32.809065+00:00
-- url     : https://prove2.me/theorems/a008b11c-9363-51f2-bfbd-156829ea5bbc
-- title:
--   Ln34: u3up Pf of R
-- statement:
--   The Ln34 construction uses the u3up Pf of R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U3upPfFilCAnti.lean#L136-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U3upPfFilCAnti.lean#L136-L162

import Definitions.hex_83.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionHypothesis
import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_2d.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_NinLamPf
import Definitions.hex_4e.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GamPiPf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct

theorem Formalism.MainNotions.N.Ln34.u3upPf_ofR (D : D7) (HW : HWOf D.loc) (hMF : modelFR D HW) (hW : wKillR D HW)
    (hNL : ninLamR D HW) (hGP : gamPiR D HW) : UpSlotProposition D HW := by sorry
