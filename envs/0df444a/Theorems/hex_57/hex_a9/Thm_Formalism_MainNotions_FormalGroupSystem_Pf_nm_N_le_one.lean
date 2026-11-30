-- Prove2me | Theorems.hex_57.hex_a9.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_N_le_one
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nm_N_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:59:03.500139+00:00
-- url     : https://prove2.me/theorems/57a9836f-7d4e-56f6-ab0f-04891c81b6f7
-- title:
--   Pf: nm N le one
-- statement:
--   The Pf construction uses the nm N le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmNEqZero.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmNEqZero.lean#L67-L74

import Definitions.hex_b6.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RationalLowerBounds
import Definitions.hex_d9.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NmNEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open scoped Classical
variable {K : Type*} [Field K] {R : Subring K} {p : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nm_N_le_one (h : nm_Hyp R p) (x : K) : nm_N R p x ≤ 1 ↔ x ∈ R := by sorry
