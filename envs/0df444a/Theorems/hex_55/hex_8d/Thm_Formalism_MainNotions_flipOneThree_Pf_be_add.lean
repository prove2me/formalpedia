-- Prove2me | Theorems.hex_55.hex_8d.Thm_Formalism_MainNotions_flipOneThree_Pf_be_add
-- name    : Formalism.MainNotions.flipOneThree.Pf.be_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:07:21.538716+00:00
-- url     : https://prove2.me/theorems/558daa79-14e0-48fa-b5d2-2f656428f5a9
-- title:
--   Pf: be add
-- statement:
--   The Pf construction uses the be add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoLowerBoundOfEdgeCount.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoLowerBoundOfEdgeCount.lean#L51-L52

import Definitions.hex_a4.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsUnitDetOfOneAdd
import Definitions.hex_33.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundOfEdgeCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)

theorem Formalism.MainNotions.flipOneThree.Pf.be_add (F : Vsp R.Kf lam0) (G G' : Module.Dual R.Kf (Vsp R.Kf lam0)) :
    be p 1 lam0 F (G + G') = be p 1 lam0 F G + be p 1 lam0 F G' := by sorry
