-- Prove2me | Theorems.hex_cb.hex_16.Thm_GlobalTheory_AnRead_topInt_baseChange
-- name    : GlobalTheory.AnRead.topInt_baseChange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:45:22.793092+00:00
-- url     : https://prove2.me/theorems/cb16e285-554b-51b7-9175-c543ccc682b4
-- title:
--   An Read: top Int base Change
-- statement:
--   The An Read construction uses the top Int base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoordsBaseChange.lean#L107-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoordsBaseChange.lean#L107-L155

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordsBaseChange
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField Set MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX isPushout_sections)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing GlobalTheory.TopForm GlobalTheory.ChartGlue
open GlobalTheory
variable {k k' : Type} [CommRing k] [CommRing k'] {ρ : k →+* k'} {Y Y' : Scheme.{0}} {p : Y ⟶ Sp k}
  {p' : Y' ⟶ Sp k'} {r : Y' ⟶ Y} {σ : k →+* ℂ} {τ : k' →+* ℂ} {D : ℕ} {m : CxPts p' τ → CxPts p σ}
variable [SmoothOfRelativeDimension D p] [SmoothOfRelativeDimension D p']
variable {B : LB Y} {B' : LB Y'}

theorem GlobalTheory.AnRead.topInt_baseChange [SecondCountableTopology (CxPts p σ)] [SecondCountableTopology (CxPts p' τ)]
    (H : IsPullback r p' p (spMap ρ)) (hm : ∀ z, (m z).1 = z.1 ≫ r) (hb : Function.Bijective m)
    (R : AnRead p σ D) (R' : AnRead p' τ D) (K : CanonLB p D) (b : ChartPull B' B r)
    {φ : Weight p σ B} {φ' : Weight p' τ B'}
    (hφ : ∀ i z, z ∈ ptsIn p' τ (B'.U i) → φ'.φ i z = φ.φ (b.idx i) (m z))
    {f : (tens K.bundle B).ι → CxPts p σ → ℂ} (hf : f ∈ fibSec p σ _)
    {f' : (tens (K.baseChange H).bundle B').ι → CxPts p' τ → ℂ}
    (hf' : ∀ a i z, z ∈ ptsIn p' τ ((K.baseChange H).bundle.U a) → z ∈ ptsIn p' τ (B'.U i) →
      f' (a, i) z = f (a PUnit.unit, b.idx i) (m z)) :
    R'.topInt (K.baseChange H) φ' f' = R.topInt K φ f := by sorry
