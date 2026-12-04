-- Prove2me | Theorems.hex_5a.hex_28.Thm_P2M_ChowFormHeightComparison__CF_P_exists_ch_47c0d4289d50
-- name    : P2M_ChowFormHeightComparison__CF_P_exists_ch_47c0d4289d50
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:14:47.618956+00:00
-- url     : https://prove2.me/theorems/5a28962f-175f-5cc7-9f2b-ce1771c5cc9b
-- title:
--   P2 M Chow Form Height Comparison  CF P exists ch 47c0d4289d50: P2 M Chow Form Height Comparison  CF P exists ch 47c0d4289d50
-- statement:
--   The P2 M Chow Form Height Comparison  CF P exists ch 47c0d4289d50 construction uses the P2 M Chow Form Height Comparison  CF P exists ch 47c0d4289d50 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L50-L52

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

theorem P2M_ChowFormHeightComparison__CF_P_exists_ch_47c0d4289d50 (hE : Emb p s) (k : Fin m) : ∃ t, Ch p s k t := by sorry

alias «ChowFormHeightComparison₂».«CF».«P».«exists_ch» := P2M_ChowFormHeightComparison__CF_P_exists_ch_47c0d4289d50
