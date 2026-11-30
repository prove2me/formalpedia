-- Prove2me | Theorems.hex_6e.hex_51.Thm_Formalism_MainNotions_N_Ln34_DescentValuation_down_of_models
-- name    : Formalism.MainNotions.N.Ln34.DescentValuation.down_of_models
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:14:05.832124+00:00
-- url     : https://prove2.me/theorems/6e51cc30-2ecf-5803-a565-677b31b562b5
-- title:
--   Descent Valuation: down of models
-- statement:
--   The Descent Valuation construction uses the down of models property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DescentValuation.lean#L183-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DescentValuation.lean#L183-L183

import Definitions.hex_83.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionHypothesis
import Definitions.hex_ec.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionOfModels
import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
import Definitions.hex_7e.hex_17.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ClassMapPf
import Definitions.hex_6a.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdCondition
import Definitions.hex_a3.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3downPfFildRConst
import Definitions.hex_d8.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_WLocal
import Definitions.hex_76.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DescentValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
open Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf

theorem Formalism.MainNotions.N.Ln34.DescentValuation.down_of_models : Formalism.MainNotions.N.Ln34.DownSlotOfModels := by sorry
