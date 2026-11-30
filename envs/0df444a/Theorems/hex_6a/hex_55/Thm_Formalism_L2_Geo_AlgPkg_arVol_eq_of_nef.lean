-- Prove2me | Theorems.hex_6a.hex_55.Thm_Formalism_L2_Geo_AlgPkg_arVol_eq_of_nef
-- name    : Formalism.L2.Geo.AlgPkg.arVol_eq_of_nef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:44:24.18374+00:00
-- url     : https://prove2.me/theorems/6a559310-98f7-54f7-bd4f-761674b40cea
-- title:
--   Alg Pkg: ar Vol eq of nef
-- statement:
--   The Alg Pkg construction uses the ar Vol eq of nef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/ArVolEqOfNef.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/ArVolEqOfNef.lean#L51-L53

import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_47.hex_ee.Def_Formalism_LocalToGlobal_LatticeGeometry_ArVolEqOfNef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7}
open Formalism.L2.Geo.AlgPkg
variable {G : DV.Geo D.what₂.LL} {Tau : Type} [Fintype Tau] {N : ℕ} {Comp : Type} [Fintype Comp]
  (A : AlgPkg G Tau N Comp)

theorem Formalism.L2.Geo.AlgPkg.arVol_eq_of_nef (h : ∀ (Y : G.Var) (Lb : G.Adl Y), G.nefA Y Lb → G.arVol Y Lb = G.arTop Y Lb)
    (L : A.ALB) (hL : A.arNef L) : A.arVol L = ∑ c, A.arSelfC L c := by sorry
