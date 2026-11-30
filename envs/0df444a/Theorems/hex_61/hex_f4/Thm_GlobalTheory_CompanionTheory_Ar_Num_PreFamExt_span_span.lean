-- Prove2me | Theorems.hex_61.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_span_span
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.span_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:12:24.755011+00:00
-- url     : https://prove2.me/theorems/61f40b17-f21b-46be-81d2-4a52119433a1
-- title:
--   Pre Fam Ext: span span
-- statement:
--   The Pre Fam Ext construction uses the span span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentGenericFibre.lean#L20-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentGenericFibre.lean#L20-L45

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_42.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBaseChangeLargerRingHoldsStatement
import Definitions.hex_98.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerLiftOfEmbedding
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentGenericFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
variable {O O' Ω' C : Type} [CommRing O] [CommRing O'] [Field Ω'] [Field C] [Algebra O Ω'] [Algebra O' C]
  [Algebra Ω' C]

theorem GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.span_span {V₀ V₁ V₂ : Type} [AddCommGroup V₁] [Module Ω' V₁] [AddCommGroup V₂] [Module C V₂]
    (R₁ : Subalgebra O Ω') (RC : Subalgebra O' C) (hR : ∀ a ∈ R₁, algebraMap Ω' C a ∈ RC) (g : V₁ →+ V₂)
    (hg : ∀ (a : Ω') (v : V₁), g (a • v) = algebraMap Ω' C a • g v) (h : V₀ → V₁) (S : Set V₀) :
    spanOver RC (g '' (spanOver R₁ (h '' S) : Set V₁)) = spanOver RC ((fun v => g (h v)) '' S) := by sorry
