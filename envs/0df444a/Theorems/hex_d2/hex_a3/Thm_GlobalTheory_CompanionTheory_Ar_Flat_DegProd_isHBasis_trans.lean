-- Prove2me | Theorems.hex_d2.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegProd_isHBasis_trans
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.DegProd.isHBasis_trans
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:55:05.220072+00:00
-- url     : https://prove2.me/theorems/d2a365a5-8d43-5baa-9ce4-31887ec206cb
-- title:
--   Deg Prod: is HBasis trans
-- statement:
--   The Deg Prod construction uses the is HBasis trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationBoundedFrame.lean#L204-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationBoundedFrame.lean#L204-L220

import Mathlib
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Definitions.hex_4e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExistStatement
import Definitions.hex_a6.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyHodgeLatticeDataStatement
import Definitions.hex_b9.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenSecondStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_df.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuations
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_a0.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationBoundedFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegProd
open Module
variable {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)] {K : Type} [Field K] {C : ACurve K}
  {p d r : ℕ} (F : Family C p d (𝓞 E)) (i : C.I)

theorem GlobalTheory.CompanionTheory.Ar.Flat.DegProd.isHBasis_trans
    {x : Fin r → (Fin d → (C.v i).valuationSubring) × (Fin d → (C.v i).valuationSubring)}
    (hx : IsHBasis (F.Bi i) x) :
    IsHBasis F.B fun j => transH (F.φ i) (F.ψ i) (F.lam i) (vmap (C.v i).valuationSubring.subtype (x j)) := by sorry
