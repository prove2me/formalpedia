-- Prove2me | Theorems.hex_98.hex_09.Thm_Formalism_MainNotions_ColumnSystems_Pf_sv_xi
-- name    : Formalism.MainNotions.ColumnSystems.Pf.sv_xi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:27:10.537464+00:00
-- url     : https://prove2.me/theorems/98095a78-5310-5d1b-86f1-f8d18a348f16
-- title:
--   Pf: sv xi
-- statement:
--   The Pf construction uses the sv xi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymbolVariableLowerLetter.lean#L154-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymbolVariableLowerLetter.lean#L154-L159

import Definitions.hex_81.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DegSplit
import Definitions.hex_19.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TopOddNeEnd
import Definitions.hex_73.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymbolVariableLowerLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT))

theorem Formalism.MainNotions.ColumnSystems.Pf.sv_xi (c : Fin X.m) :
    symVar C0 CE1 CE2 X j (Sum.inl (Fin.last (2 * segS X.TT j + 1), c)) = ((topEnd X j, false), c.succ) := by sorry
