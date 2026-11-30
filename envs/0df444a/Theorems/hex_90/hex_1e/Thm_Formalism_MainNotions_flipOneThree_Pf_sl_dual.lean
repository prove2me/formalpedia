-- Prove2me | Theorems.hex_90.hex_1e.Thm_Formalism_MainNotions_flipOneThree_Pf_sl_dual
-- name    : Formalism.MainNotions.flipOneThree.Pf.sl_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:03:20.237538+00:00
-- url     : https://prove2.me/theorems/901e2a95-9824-5af8-a5cf-082856b925c6
-- title:
--   Pf: sl dual
-- statement:
--   The Pf construction uses the sl dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RestHLTransport.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RestHLTransport.lean#L71-L77

import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Definitions.hex_15.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RestHLTransport
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {O₁ K₁ V₁ O₂ K₂ V₂ : Type*} [CommRing O₁] [Field K₁] [Algebra O₁ K₁] [AddCommGroup V₁] [Module K₁ V₁]
  [Module O₁ V₁] [IsScalarTower O₁ K₁ V₁] [CommRing O₂] [Field K₂] [Algebra O₂ K₂] [AddCommGroup V₂] [Module K₂ V₂]
  [Module O₂ V₂] [IsScalarTower O₂ K₂ V₂] (φO : O₁ ≃+* O₂) (φK : K₁ ≃+* K₂) (Ψ : V₁ ≃+ V₂)

theorem Formalism.MainNotions.flipOneThree.Pf.sl_dual (hΨ : ∀ (c : K₁) v, Ψ (c • v) = φK c • Ψ v) (hOK : ∀ x, φK (algebraMap O₁ K₁ x) = algebraMap O₂ K₂ (φO x)) {M : Submodule O₁ V₁}
    {M' : Submodule O₂ V₂} (h : ∀ x, x ∈ M ↔ Ψ x ∈ M') {G : Module.Dual K₁ V₁}
    (hG : G ∈ Formalism.GradedWeylDivisibility.dualLat O₁ K₁ M) : dT φK Ψ hΨ G ∈ Formalism.GradedWeylDivisibility.dualLat O₂ K₂ M' := by sorry
