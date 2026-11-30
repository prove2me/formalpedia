-- Prove2me | Theorems.hex_9b.hex_3c.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_nlam_inv
-- name    : Formalism.L2.SG.Pf.RelativeIndexFlags.nlam_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:50:34.430989+00:00
-- url     : https://prove2.me/theorems/9b3cab68-cce4-40b8-b873-dfcba0722dd1
-- title:
--   Relative Index Flags: nlam inv
-- statement:
--   The Relative Index Flags construction uses the nlam inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean#L127-L130

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_dd.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}
variable {r : ℕ}

theorem Formalism.L2.SG.Pf.RelativeIndexFlags.nlam_inv {T : E} {F : LFlag S r T} {a : S.V ≃ₗ[E] S.V} (ha : a ∈ NLam Λ F) :
    a⁻¹ ∈ NLam Λ F := by sorry
