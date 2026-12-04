-- Prove2me | Theorems.hex_7a.hex_5b.Thm_P2M_GroundTheory_Arith_SchemeCoh_quotPow__app_eq_zero_iff_9b0cba3c1633
-- name    : P2M_GroundTheory_Arith_SchemeCoh_quotPow__app_eq_zero_iff_9b0cba3c1633
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:55:21.645268+00:00
-- url     : https://prove2.me/theorems/7a5b56f1-1800-5f15-8c53-8a406acf2d47
-- title:
--   P2 M Ground Theory Arith Scheme Coh quot Pow  app eq zero iff 9b0cba3c1633: P2 M Ground Theory Arith Scheme Coh quot Pow  app eq zero iff 9b0cba3c1633
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh quot Pow  app eq zero iff 9b0cba3c1633 construction uses the P2 M Ground Theory Arith Scheme Coh quot Pow  app eq zero iff 9b0cba3c1633 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdeal.lean#L205-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdeal.lean#L205-L209

import Mathlib
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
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
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [X.Over (Spec (.of A))]
attribute [local instance] algebraOfOver
variable (I : Ideal A) (F : X.Modules)
variable [F.IsQuasicoherent]

theorem P2M_GroundTheory_Arith_SchemeCoh_quotPow__app_eq_zero_iff_9b0cba3c1633 {V : X.Opens} (hV : IsAffineOpen V) (n : ℕ) (m : Γ(F, V)) :
    (quotPowπ I F n).app V m = 0 ↔
      m ∈ (Ideal.map (toFunctions V) (I ^ (n + 1)) • ⊤ : Submodule Γ(X, V) Γ(F, V)) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«quotPowπ_app_eq_zero_iff» := P2M_GroundTheory_Arith_SchemeCoh_quotPow__app_eq_zero_iff_9b0cba3c1633
