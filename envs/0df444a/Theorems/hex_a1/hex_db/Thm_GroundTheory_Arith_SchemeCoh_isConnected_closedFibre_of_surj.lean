-- Prove2me | Theorems.hex_a1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_isConnected_closedFibre_of_surj
-- name    : GroundTheory.Arith.SchemeCoh.isConnected_closedFibre_of_surj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:54:12.704487+00:00
-- url     : https://prove2.me/theorems/a1db5297-32cb-5667-8a27-10247cc9e26a
-- title:
--   Scheme Coh: is Connected closed Fibre of surj
-- statement:
--   The Scheme Coh construction uses the is Connected closed Fibre of surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ZariskiSplit.lean#L158-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ZariskiSplit.lean#L158-L203

import Mathlib
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
import Definitions.hex_c1.hex_57.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiSplit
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits IsLocalRing MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {X : Scheme.{u}}
  [X.Over (Spec (.of A))]
variable {W₁ W₂ : X.Opens} (hcov : W₁ ⊔ W₂ = ⊤)
  (hdisj : Disjoint ((W₁ ⊓ W₂ : X.Opens) : Set X) (closedFibre (A := A) X))
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {X : Scheme.{u}}
  [X.Over (Spec (.of A))]

theorem GroundTheory.Arith.SchemeCoh.isConnected_closedFibre_of_surj [IsProper (X ↘ Spec (.of A))]
    (hΓ : Function.Bijective (algebraMap A Γ(X, ⊤)))
    (hsurj : ∀ x : (∀ n, Sheaf.H.{u} (modulesAb (fibreQuot A X n)) 0),
      x ∈ towerLimit (fibreTower A X) → x 0 ∈ LinearMap.range
      (H.linearMap.{u} A (quotPowπ (maximalIdeal A) (𝟙_ X.Modules) 0) 0)) :
    _root_.IsConnected (closedFibre (A := A) X) := by sorry
