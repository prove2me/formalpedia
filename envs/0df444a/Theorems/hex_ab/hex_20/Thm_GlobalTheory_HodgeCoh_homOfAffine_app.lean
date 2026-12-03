-- Prove2me | Theorems.hex_ab.hex_20.Thm_GlobalTheory_HodgeCoh_homOfAffine_app
-- name    : GlobalTheory.HodgeCoh.homOfAffine_app
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:22:10.877226+00:00
-- url     : https://prove2.me/theorems/ab20c189-2108-503f-8c7e-c6cd795e1dc5
-- title:
--   Hodge Coh: hom Of Affine app
-- statement:
--   The Hodge Coh construction uses the hom Of Affine app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L377-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L377-L378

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

theorem GlobalTheory.HodgeCoh.homOfAffine_app (U : X.affineOpens) (x : Γ(G, U.1)) :
    (homOfAffine φ hφ).app U.1 x = φ U x := by sorry
