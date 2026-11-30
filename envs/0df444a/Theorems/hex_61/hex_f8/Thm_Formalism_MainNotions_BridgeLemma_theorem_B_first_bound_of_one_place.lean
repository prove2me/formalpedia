-- Prove2me | Theorems.hex_61.hex_f8.Thm_Formalism_MainNotions_BridgeLemma_theorem_B_first_bound_of_one_place
-- name    : Formalism.MainNotions.BridgeLemma.theorem_B_first_bound_of_one_place
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:56.498909+00:00
-- url     : https://prove2.me/theorems/61f803d0-004a-5997-80d3-7f586bbe0648
-- title:
--   Bridge Lemma: theorem B first bound of one place
-- statement:
--   The Bridge Lemma construction uses the theorem B first bound of one place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L179-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L179-L181

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable (D : D7)

theorem Formalism.MainNotions.BridgeLemma.theorem_B_first_bound_of_one_place {Ch Cg CK : ℝ} {A : ℕ} (hCg : 2 ≤ Cg)
    (hO : BesselShellMomentBounds.OnePlace D Ch Cg 0 (fun _ _ _ _ => True) A CK 4 0) : UniformConstantsAndStatements.TelescopingFormStatement D Ch Cg (CK + 6) := by sorry
