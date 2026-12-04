-- Prove2me | Theorems.hex_ac.hex_d2.Thm_GroundTheory_Arith_SchemeCoh_splitSection_spec
-- name    : GroundTheory.Arith.SchemeCoh.splitSection_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:55:09.08595+00:00
-- url     : https://prove2.me/theorems/acd2e385-2ac6-5408-89f6-bdc16f056266
-- title:
--   Scheme Coh: split Section spec
-- statement:
--   The Scheme Coh construction uses the split Section spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ZariskiSplit.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ZariskiSplit.lean#L62-L67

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

theorem GroundTheory.Arith.SchemeCoh.splitSection_spec (n : ℕ) :
    resF (fibreQuot A X n) (le_top : W₁ ≤ ⊤) (splitSection A hcov hdisj n) =
        resF (fibreQuot A X n) (le_top : W₁ ≤ ⊤) (fibreOne A X n) ∧
      resF (fibreQuot A X n) (le_top : W₂ ≤ ⊤) (splitSection A hcov hdisj n) = 0 := by sorry
