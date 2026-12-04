-- Prove2me | Theorems.hex_7f.hex_83.Thm_Formalism_L2_Geo_formsTieX_of_cusp
-- name    : Formalism.L2.Geo.formsTieX_of_cusp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:49:35.4088+00:00
-- url     : https://prove2.me/theorems/7f837896-67c7-5815-9ee9-0e5b87f044ed
-- title:
--   Geo: forms Tie X of cusp
-- statement:
--   The Geo construction uses the forms Tie X of cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean#L55-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean#L55-L100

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

theorem Formalism.L2.Geo.formsTieX_of_cusp (X : DivX D) (F : ShimFam D X.geo X.Lev)
    (ePl : ∀ (p : ℕ) [Fact p.Prime], X.PlP p ≃ PlL D p)
    (eC : ∀ j, 1 ≤ j → j ≤ D.R.m → X.Comp j ≃ (F.U (datW D F.κg j)).Comp)
    (hT : TiedX (jC := F.jC) (ng := F.ng) X F.levPr F.levPr_prime F.κg ePl F.U eC)
    (hC : CuspTieX X) : FormsTieX X F eC := by sorry
