-- Prove2me | Theorems.hex_b2.hex_fe.Thm_Formalism_L2_G_tau_top_places_iff
-- name    : Formalism.L2.G.tau_top_places_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:50.729708+00:00
-- url     : https://prove2.me/theorems/b2feccae-fccb-594e-b7e3-0e0fbdd099cc
-- title:
--   G: tau top places iff
-- statement:
--   The G construction uses the tau top places iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/TauTopPlacesIff.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/TauTopPlacesIff.lean#L40-L42

import Definitions.hex_82.hex_ac.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_WLeWjOne
import Definitions.hex_09.hex_86.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_InstRecFillG
import Definitions.hex_22.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_GatRecStepFrob
import Definitions.hex_25.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_TauTopPlacesIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.UG Formalism.MainNotions.G Formalism.FrobeniusOrbits
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.G.tau_top_places_iff (D : D7) (t : HH D) : D.R.tau1 t ∈ D.host.topPlaces ↔ t ∈ D.host.TT := by sorry
