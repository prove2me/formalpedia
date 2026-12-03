-- Prove2me | Theorems.hex_c4.hex_7e.Thm_GlobalTheory_HodgeCoh_hom_ext_affine
-- name    : GlobalTheory.HodgeCoh.hom_ext_affine
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:22:09.911183+00:00
-- url     : https://prove2.me/theorems/c47ee3f6-68fd-547e-bbf2-997cedfaa6de
-- title:
--   Hodge Coh: hom ext affine
-- statement:
--   The Hodge Coh construction uses the hom ext affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L382-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L382-L389

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
variable {X : Scheme.{0}} {G F : X.Modules}
variable (φ : ∀ U : X.affineOpens, Γ(G, U.1) →ₗ[Γ(X, U.1)] Γ(F, U.1))
  (hφ : ∀ (U V : X.affineOpens) (h : V.1 ≤ U.1) (x : Γ(G, U.1)),
    F.presheaf.map (homOfLE h).op (φ U x) = φ V (G.presheaf.map (homOfLE h).op x))
omit φ hφ

theorem GlobalTheory.HodgeCoh.hom_ext_affine {a b : G ⟶ F}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ x, a.app U x = b.app U x) : a = b := by sorry
