-- Prove2me | Theorems.hex_9b.hex_48.Thm_Formalism_MainNotions_N_Ln34_integrality_from_metric_of_large_constant
-- name    : Formalism.MainNotions.N.Ln34.integrality_from_metric_of_large_constant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:56:01.178671+00:00
-- url     : https://prove2.me/theorems/9b481fe6-ef99-5077-9549-f75aef5d8a35
-- title:
--   Ln34: integrality from metric of large constant
-- statement:
--   The Ln34 construction uses the integrality from metric of large constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/MainFinal.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/MainFinal.lean#L10-L14

import Definitions.hex_a3.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_MainPf
import Definitions.hex_72.hex_39.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U1linkPf
import Definitions.hex_58.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_MainFinal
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

theorem Formalism.MainNotions.N.Ln34.integrality_from_metric_of_large_constant :
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
      (CA CB CK C : ℝ), 160 ≤ C → FontExAll D HW F → DdRFull D → DiRank D HW F Cm →
        IntegralityFromMetric D HW F Cm CA CB CK C := by sorry
