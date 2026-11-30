-- Prove2me | Theorems.hex_71.hex_90.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_maps_of_sub
-- name    : Formalism.L2.SG.Pf.RelativeIndexFlags.maps_of_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:04:25.514+00:00
-- url     : https://prove2.me/theorems/71903cc3-a46a-429f-af2c-53b50444a259
-- title:
--   Relative Index Flags: maps of sub
-- statement:
--   The Relative Index Flags construction uses the maps of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean#L53-L57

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

theorem Formalism.L2.SG.Pf.RelativeIndexFlags.maps_of_sub {g : S.V ≃ₗ[E] S.V} {A B : Submodule E S.V} (hAB : A ≤ B)
    (h : ∀ x ∈ B, g x - x ∈ A) : ∀ x ∈ B, g x ∈ B := by sorry
