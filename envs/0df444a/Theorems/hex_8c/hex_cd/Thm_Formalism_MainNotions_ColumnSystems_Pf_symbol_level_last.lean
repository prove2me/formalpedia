-- Prove2me | Theorems.hex_8c.hex_cd.Thm_Formalism_MainNotions_ColumnSystems_Pf_symbol_level_last
-- name    : Formalism.MainNotions.ColumnSystems.Pf.symbol_level_last
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:27:10.555494+00:00
-- url     : https://prove2.me/theorems/8ccdb91a-3498-58dc-90fb-f39443e31e06
-- title:
--   Pf: symbol level last
-- statement:
--   The Pf construction uses the symbol level last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymbolVariableLowerLetter.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymbolVariableLowerLetter.lean#L91-L93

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

theorem Formalism.MainNotions.ColumnSystems.Pf.symbol_level_last (β : Bool) : symLev X.p C0 CE1 CE2 X j (Sum.inr (Fin.last _, β)) = 1 := by sorry
