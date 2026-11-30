-- Prove2me | Theorems.hex_d1.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_sum_uTop
-- name    : Formalism.MainNotions.ColumnSystems.Pf.sum_uTop
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:27:10.551184+00:00
-- url     : https://prove2.me/theorems/d1c872e2-bc11-593f-bb13-93eee680ae8e
-- title:
--   Pf: sum u Top
-- statement:
--   The Pf construction uses the sum u Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymbolVariableLowerLetter.lean#L53-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymbolVariableLowerLetter.lean#L53-L67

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

theorem Formalism.MainNotions.ColumnSystems.Pf.sum_uTop {s : ℕ} (S : SegData s) (g : Fin s → ℕ) :
    ∑ l : Fin S.t, g (uTop S l) = ∑ i : Fin s, if S.sigma ≤ i.val then g i else 0 := by sorry
