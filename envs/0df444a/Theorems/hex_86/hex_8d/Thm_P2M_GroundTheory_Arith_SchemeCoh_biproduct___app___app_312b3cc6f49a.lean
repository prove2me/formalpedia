-- Prove2me | Theorems.hex_86.hex_8d.Thm_P2M_GroundTheory_Arith_SchemeCoh_biproduct___app___app_312b3cc6f49a
-- name    : P2M_GroundTheory_Arith_SchemeCoh_biproduct___app___app_312b3cc6f49a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:30:26.171527+00:00
-- url     : https://prove2.me/theorems/868d91b5-7726-54e2-adb2-087e56926795
-- title:
--   P2 M Ground Theory Arith Scheme Coh biproduct   app   app 312b3cc6f49a: P2 M Ground Theory Arith Scheme Coh biproduct   app   app 312b3cc6f49a
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh biproduct   app   app 312b3cc6f49a construction uses the P2 M Ground Theory Arith Scheme Coh biproduct   app   app 312b3cc6f49a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/HasFiniteBiproductsModules.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/HasFiniteBiproductsModules.lean#L45-L51

import Mathlib
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → X.Modules)

theorem P2M_GroundTheory_Arith_SchemeCoh_biproduct___app___app_312b3cc6f49a (U : X.Opens) (i j : ι) (x : Γ(M i, U)) :
    (biproduct.π M j).app U ((biproduct.ι M i).app U x) =
      if h : i = j then (eqToHom (congrArg M h)).app U x else 0 := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«biproduct_π_app_ι_app» := P2M_GroundTheory_Arith_SchemeCoh_biproduct___app___app_312b3cc6f49a
