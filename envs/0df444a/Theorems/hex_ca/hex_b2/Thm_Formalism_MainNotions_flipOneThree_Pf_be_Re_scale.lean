-- Prove2me | Theorems.hex_ca.hex_b2.Thm_Formalism_MainNotions_flipOneThree_Pf_be_Re_scale
-- name    : Formalism.MainNotions.flipOneThree.Pf.be_Re_scale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:58:42.772248+00:00
-- url     : https://prove2.me/theorems/cab2f848-6d82-5b77-a340-8640034ee3f9
-- title:
--   Pf: be Re scale
-- statement:
--   The Pf construction uses the be Re scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoLowerBoundOfEdgeCount.lean#L102-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoLowerBoundOfEdgeCount.lean#L102-L111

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

theorem Formalism.MainNotions.flipOneThree.Pf.be_Re_scale (e : Edge R.W R.Qq (m + 1)) (c : ℕ) {F : Vsp R.Kf lam0}
    {G : Module.Dual R.Kf (Vsp R.Kf lam0)} (hF : F ∈ Re p R.ι R.σ R.w 1 lam0 e)
    (hG : G ∈ scale (algebraMap R.O R.Kf R.w ^ (c : ℤ)) (Re' p R.ι R.σ R.w 1 lam0 e)) :
    ∃ b : R.O, be p 1 lam0 F G = algebraMap R.O R.Kf (R.w ^ c * b) := by sorry
