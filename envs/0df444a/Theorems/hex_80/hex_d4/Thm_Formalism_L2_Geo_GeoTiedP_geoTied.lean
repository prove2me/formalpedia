-- Prove2me | Theorems.hex_80.hex_d4.Thm_Formalism_L2_Geo_GeoTiedP_geoTied
-- name    : Formalism.L2.Geo.GeoTiedP.geoTied
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:46:31.471819+00:00
-- url     : https://prove2.me/theorems/80d4e4b9-6ee7-5c39-85ed-c3e08fa06ff3
-- title:
--   Geo Tied P: geo Tied
-- statement:
--   The Geo Tied P construction uses the geo Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean#L136-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean#L136-L138

import Definitions.hex_e9.hex_94.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}

theorem Formalism.L2.Geo.GeoTiedP.geoTied {X : DivX D} {inK : X.Lev → ℕ → Prop} (h : GeoTiedP X inK) : GeoTied X := by sorry
