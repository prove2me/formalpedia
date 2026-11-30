-- Prove2me | Theorems.hex_9e.hex_e9.Thm_Formalism_MainNotions_flipOneThree_Pf_dT_smul
-- name    : Formalism.MainNotions.flipOneThree.Pf.dT_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:58:48.103554+00:00
-- url     : https://prove2.me/theorems/9ee92227-00ec-5299-b130-7a8a4d8b9096
-- title:
--   Pf: d T smul
-- statement:
--   The Pf construction uses the d T smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RestHLTransport.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RestHLTransport.lean#L56-L59

import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Definitions.hex_15.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RestHLTransport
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

theorem Formalism.MainNotions.flipOneThree.Pf.dT_smul (hΨ : ∀ (c : K₁) v, Ψ (c • v) = φK c • Ψ v) (c : K₁) (G : Module.Dual K₁ V₁) : dT φK Ψ hΨ (c • G) = φK c • dT φK Ψ hΨ G := by sorry
