-- Prove2me | Theorems.hex_4a.hex_7f.Thm_Formalism_L2_SG_Pf_span_smul_e_mapL
-- name    : Formalism.L2.SG.Pf.span_smul_e_mapL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:40:43.353873+00:00
-- url     : https://prove2.me/theorems/4a7f370d-8d16-5d3a-bdf2-1738f6d0d6f0
-- title:
--   Pf: span smul e map L
-- statement:
--   The Pf construction uses the span smul e map L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L409-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L409-L414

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
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) {T : E}

theorem Formalism.L2.SG.Pf.span_smul_e_mapL (F : LFlag S r T) (c : Fin r → E) :
    Submodule.span (𝓞 E) (Set.range fun a => c a • (mapL β hβ F).fl.e a) =
      Formalism.HermitianLatticesTheory.gmap β (Submodule.span (𝓞 E) (Set.range fun a => c a • F.fl.e a)) := by sorry
