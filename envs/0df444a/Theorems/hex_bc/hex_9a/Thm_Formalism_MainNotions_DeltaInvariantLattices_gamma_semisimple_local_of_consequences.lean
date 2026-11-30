-- Prove2me | Theorems.hex_bc.hex_9a.Thm_Formalism_MainNotions_DeltaInvariantLattices_gamma_semisimple_local_of_consequences
-- name    : Formalism.MainNotions.DeltaInvariantLattices.gamma_semisimple_local_of_consequences
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:31:11.549264+00:00
-- url     : https://prove2.me/theorems/bc9af3d4-8562-51eb-8d7b-b91df8e94ab2
-- title:
--   Delta Invariant Lattices: gamma semisimple local of consequences
-- statement:
--   The Delta Invariant Lattices construction uses the gamma semisimple local of consequences property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSemisimpleLocalOfConsequences.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSemisimpleLocalOfConsequences.lean#L102-L104

import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations

theorem Formalism.MainNotions.DeltaInvariantLattices.gamma_semisimple_local_of_consequences {D : Formalism.BasicNotions.D7} {HW : HWOf D.loc} {F : FonOf D.loc D.locA HW}
    (h : cons D HW F) : gammaSemisimpleQuotientGlobal D HW F := by sorry
