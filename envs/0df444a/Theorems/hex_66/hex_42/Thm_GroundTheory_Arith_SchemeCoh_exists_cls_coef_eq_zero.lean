-- Prove2me | Theorems.hex_66.hex_42.Thm_GroundTheory_Arith_SchemeCoh_exists_cls_coef_eq_zero
-- name    : GroundTheory.Arith.SchemeCoh.exists_cls_coef_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:00:14.728674+00:00
-- url     : https://prove2.me/theorems/6642a183-bbd8-5e6f-92a1-1b29a8ef705d
-- title:
--   Scheme Coh: exists cls coef eq zero
-- statement:
--   The Scheme Coh construction uses the exists cls coef eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCechLemmas.lean#L62-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCechLemmas.lean#L62-L78

import Mathlib
import Definitions.hex_b2.hex_17.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalDegreeCech
import Definitions.hex_18.hex_80.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCechLemmas
import Theorems.hex_70.hex_d5.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isAffineOpen_inter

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
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules} [F.IsQuasicoherent] (hF : IsCoherent F)
  {ι : Type u} (𝔘 : ι → X.Opens)
  (hU : ∀ (m : ℕ) (t : Fin (m + 1) → ι), IsAffineOpen (⨅ a, 𝔘 (t a))) (p : ℕ)
set_option maxHeartbeats 2000000

theorem GroundTheory.Arith.SchemeCoh.exists_cls_coef_eq_zero [Finite ι] (x : cechH (reesPre I F) 𝔘 p) :
    ∃ (σ : Cochain (reesPre I F) 𝔘 p) (hσ : d (reesPre I F) 𝔘 p σ = 0) (N : ℕ),
      cls σ hσ = x ∧ ∀ n, N < n → ∀ t, reesCoef I hF (isAffineOpen_inter 𝔘 hU t) n (σ t) = 0 := by sorry
