-- Prove2me | Theorems.hex_53.hex_66.Thm_Formalism_MainNotions_N_Ln34_modelFStep_of
-- name    : Formalism.MainNotions.N.Ln34.modelFStep_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:31:57.333065+00:00
-- url     : https://prove2.me/theorems/5366e07d-1270-548b-92d4-fc7a85d55362
-- title:
--   Ln34: model FStep of
-- statement:
--   The Ln34 construction uses the model FStep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExpansionFormAll.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExpansionFormAll.lean#L43-L46

import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpansionFormAll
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

theorem Formalism.MainNotions.N.Ln34.modelFStep_of (hL : ModelFLinkStep) (hP : ExpansionFormHypothesis) :
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (CA CB CK : ℝ),
      DdRFull D → DiRank D HW F Cm → Adm1 D HW F Cm CA CB CK → modelFR D HW := by sorry
