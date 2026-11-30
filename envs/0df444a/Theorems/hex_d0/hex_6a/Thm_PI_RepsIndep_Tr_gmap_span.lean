-- Prove2me | Theorems.hex_d0.hex_6a.Thm_PI_RepsIndep_Tr_gmap_span
-- name    : PI.RepsIndep.Tr.gmap_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:19:32.976119+00:00
-- url     : https://prove2.me/theorems/d06aa82b-1954-58cd-bbfa-7f776c47da8c
-- title:
--   Tr: gmap span
-- statement:
--   The Tr construction uses the gmap span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L42-L45

import Mathlib
import Definitions.hex_2e.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeMainT
import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem PI.RepsIndep.Tr.gmap_span (γ : S.V ≃ₗ[E] S.V) (s : Set S.V) :
    Formalism.HermitianLatticesTheory.gmap γ (Submodule.span (𝓞 E) s) = Submodule.span (𝓞 E) (γ '' s) := by sorry
