-- Prove2me | Theorems.hex_4f.hex_2b.Thm_Formalism_L2_Geo_GeoTiedPL_geoTiedP
-- name    : Formalism.L2.Geo.GeoTiedPL.geoTiedP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:46:32.397378+00:00
-- url     : https://prove2.me/theorems/4f2bfdc0-7169-52b5-bd0d-9bb56d1c7a2e
-- title:
--   Geo Tied PL: geo Tied P
-- statement:
--   The Geo Tied PL construction uses the geo Tied P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean#L146-L148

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

theorem Formalism.L2.Geo.GeoTiedPL.geoTiedP {X : DivX D} {inK : X.Lev → ℕ → Prop} (h : GeoTiedPL X inK) : GeoTiedP X inK := by sorry
