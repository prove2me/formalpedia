-- Prove2me | Theorems.hex_70.hex_ef.Thm_Formalism_MainNotions_flipOneThree_Pf_be_smul
-- name    : Formalism.MainNotions.flipOneThree.Pf.be_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:07:25.303341+00:00
-- url     : https://prove2.me/theorems/70ef9cfc-e02c-51f6-ad07-1aed188aff46
-- title:
--   Pf: be smul
-- statement:
--   The Pf construction uses the be smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoLowerBoundOfEdgeCount.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoLowerBoundOfEdgeCount.lean#L54-L57

import Definitions.hex_a4.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsUnitDetOfOneAdd
import Definitions.hex_33.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundOfEdgeCount
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.flipOneThree.Pf.be_smul (F : Vsp R.Kf lam0) (c : R.O) (G : Module.Dual R.Kf (Vsp R.Kf lam0)) :
    be p 1 lam0 F (c • G) = algebraMap R.O R.Kf c * be p 1 lam0 F G := by sorry
