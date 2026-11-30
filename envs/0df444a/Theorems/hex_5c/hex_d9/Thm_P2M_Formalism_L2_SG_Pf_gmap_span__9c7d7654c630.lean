-- Prove2me | Theorems.hex_5c.hex_d9.Thm_P2M_Formalism_L2_SG_Pf_gmap_span__9c7d7654c630
-- name    : P2M_Formalism_L2_SG_Pf_gmap_span__9c7d7654c630
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:09:39.433329+00:00
-- url     : https://prove2.me/theorems/5cd9b911-e378-5966-90df-8f026f94716f
-- title:
--   P2 M Formalism L2 SG Pf gmap span  9c7d7654c630: P2 M Formalism L2 SG Pf gmap span  9c7d7654c630
-- statement:
--   The P2 M Formalism L2 SG Pf gmap span  9c7d7654c630 construction uses the P2 M Formalism L2 SG Pf gmap span  9c7d7654c630 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L45-L48

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V)

theorem P2M_Formalism_L2_SG_Pf_gmap_span__9c7d7654c630 (s : Set S.V) :
    Formalism.HermitianLatticesTheory.gmap β (Submodule.span (𝓞 E) s) = Submodule.span (𝓞 E) (β '' s) := by sorry

alias «Formalism».«L2».«SG».«Pf».«gmap_span'» := P2M_Formalism_L2_SG_Pf_gmap_span__9c7d7654c630
