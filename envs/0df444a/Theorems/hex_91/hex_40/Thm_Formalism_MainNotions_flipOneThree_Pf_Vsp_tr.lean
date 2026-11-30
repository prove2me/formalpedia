-- Prove2me | Theorems.hex_91.hex_40.Thm_Formalism_MainNotions_flipOneThree_Pf_Vsp_tr
-- name    : Formalism.MainNotions.flipOneThree.Pf.Vsp_tr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:58:43.429135+00:00
-- url     : https://prove2.me/theorems/914022d1-fd8a-5dac-bc4a-ad2a85956a3f
-- title:
--   Pf: Vsp tr
-- statement:
--   The Pf construction uses the Vsp tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L188-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L188-L196

import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
import Definitions.hex_af.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsRingChange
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {R₁ R₂ : RS p n'} (I : RSIso R₁ R₂)

theorem Formalism.MainNotions.flipOneThree.Pf.Vsp_tr {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)
    (P : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R₁.Kf) (hP : P ∈ Vsp R₁.Kf lam0) :
    I.JO.pm P ∈ Vsp R₂.Kf lam0 := by sorry
