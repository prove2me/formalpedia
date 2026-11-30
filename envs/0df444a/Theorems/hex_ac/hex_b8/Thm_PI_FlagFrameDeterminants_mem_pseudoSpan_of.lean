-- Prove2me | Theorems.hex_ac.hex_b8.Thm_PI_FlagFrameDeterminants_mem_pseudoSpan_of
-- name    : PI.FlagFrameDeterminants.mem_pseudoSpan_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:43:40.178853+00:00
-- url     : https://prove2.me/theorems/acb832d8-4539-5837-911e-5fa747044e2e
-- title:
--   Flag Frame Determinants: mem pseudo Span of
-- statement:
--   The Flag Frame Determinants construction uses the mem pseudo Span of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/FrameB.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/FrameB.lean#L44-L49

import Mathlib
import Definitions.hex_48.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameA
import Definitions.hex_13.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.FlagFrameDeterminants
open Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.IsoDetDefs
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T : E}

theorem PI.FlagFrameDeterminants.mem_pseudoSpan_of {n : ℕ} (𝔞 : Fin n → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    (e : Fin n → S.V) (c : Fin n → E) (hc : ∀ a, c a ∈ 𝔞 a) : ∑ a, c a • e a ∈ pseudoSpan 𝔞 e := by sorry
