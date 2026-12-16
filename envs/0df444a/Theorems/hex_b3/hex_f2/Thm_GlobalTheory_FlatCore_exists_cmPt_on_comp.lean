-- Prove2me | Theorems.hex_b3.hex_f2.Thm_GlobalTheory_FlatCore_exists_cmPt_on_comp
-- name    : GlobalTheory.FlatCore.exists_cmPt_on_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:37:12.90995+00:00
-- url     : https://prove2.me/theorems/b3f26046-da28-507c-9f92-16b1020eb935
-- title:
--   Flat Core: exists cm Pt on comp
-- statement:
--   The Flat Core construction uses the exists cm Pt on comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCmGoodReductionPointOnComponent.lean#L54-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCmGoodReductionPointOnComponent.lean#L54-L114

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_08.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesOnEqModel
import Definitions.hex_03.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmExistsHolds
import Definitions.hex_a1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodCmPointOfIntegralCmObject
import Definitions.hex_ad.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodCmPointAtCmBasisFrame
import Definitions.hex_74.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalLatticeFrameFlagDomainStatement
import Definitions.hex_9f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmLatticeDataUnfoldingSignatureOneZeroStatement
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmGoodReductionPointOnComponent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlatCore
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
set_option maxHeartbeats 1000000

theorem GlobalTheory.FlatCore.exists_cmPt_on_comp : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ), Laws U x → ∀ (Z : Comp Xo c), ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra c.F K) (y : FrPt Xo c K) (ρ₀ : 𝓞 K) (σ₁ : K →+* ℂ) (X : GlobalTheory.CM.CMObj H K ρ₀ σ₁ Dw.p Dw.q) (t₀ : SAB H (Sp K)), LiesOn Z y ∧ Nonempty (SABMap t₀ Xo.univ.t y.x) ∧ Nonempty (SABMap t₀ X.B.t (spMap (algebraMap (𝓞 K) K))) ∧ ∀ τ : Psi H, ((ρ₀ : 𝓞 K) : K) = algebraMap c.F K (embK c τ.1 H.rt) := by sorry
