-- Prove2me | Theorems.hex_ad.hex_36.Thm_CrystallineSemistableComparison_GeoB_exists_galMap_apply
-- name    : CrystallineSemistableComparison.GeoB.exists_galMap_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T02:33:37.753161+00:00
-- url     : https://prove2.me/theorems/ad368a55-b466-5b93-b0a8-958b7cf7e559
-- title:
--   Geo B: exists gal Map apply
-- statement:
--   The Geo B construction uses the exists gal Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/ExistsGalMapApply.lean#L13-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/ExistsGalMapApply.lean#L13-L66

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_4c.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_IsOpenStabilizer
import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_ExistsGalMapApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.GeoB
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k))

theorem CrystallineSemistableComparison.GeoB.exists_galMap_apply [IsGalois k Ω] (y z : GlobalTheory.Et.geom Ω p)
    (h : pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) y =
      pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) z) :
    ∃ σ : Ω ≃ₐ[k] Ω, GlobalTheory.Et.galMap Ω p σ y = z := by sorry
