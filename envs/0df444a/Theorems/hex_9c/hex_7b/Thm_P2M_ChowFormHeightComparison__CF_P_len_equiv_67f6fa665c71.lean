-- Prove2me | Theorems.hex_9c.hex_7b.Thm_P2M_ChowFormHeightComparison__CF_P_len_equiv_67f6fa665c71
-- name    : P2M_ChowFormHeightComparison__CF_P_len_equiv_67f6fa665c71
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:41:24.27752+00:00
-- url     : https://prove2.me/theorems/9c7b3baa-e29a-523c-90cc-d7d1d7ae0a35
-- title:
--   P2 M Chow Form Height Comparison  CF P len equiv 67f6fa665c71: P2 M Chow Form Height Comparison  CF P len equiv 67f6fa665c71
-- statement:
--   The P2 M Chow Form Height Comparison  CF P len equiv 67f6fa665c71 construction uses the P2 M Chow Form Height Comparison  CF P len equiv 67f6fa665c71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L21-L30

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.P
open ChowFormHeightComparison₂.CF.A
variable {R : Type} [CommRing R] {Z : Scheme.{0}} {B : LB Z} {m : ℕ} {p : Z ⟶ Sp R} {s : Fin m → B.Sec}

theorem P2M_ChowFormHeightComparison__CF_P_len_equiv_67f6fa665c71 {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) (a : A) :
    Module.length B (B ⧸ Ideal.span {e a}) = Module.length A (A ⧸ Ideal.span {a}) := by sorry

alias «ChowFormHeightComparison₂».«CF».«P».«len_equiv» := P2M_ChowFormHeightComparison__CF_P_len_equiv_67f6fa665c71
