-- Prove2me | Theorems.hex_ac.hex_fa.Thm_P2M_ChowFormHeightComparison__CF_V_isComb_single_9270704c0dc5
-- name    : P2M_ChowFormHeightComparison__CF_V_isComb_single_9270704c0dc5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:17:23.087888+00:00
-- url     : https://prove2.me/theorems/acfa7e65-2d19-551d-9dfc-bbc24e70e5e2
-- title:
--   P2 M Chow Form Height Comparison  CF V is Comb single 9270704c0dc5: P2 M Chow Form Height Comparison  CF V is Comb single 9270704c0dc5
-- statement:
--   The P2 M Chow Form Height Comparison  CF V is Comb single 9270704c0dc5 construction uses the P2 M Chow Form Height Comparison  CF V is Comb single 9270704c0dc5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FinrankEqOfDimZero.lean#L168-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FinrankEqOfDimZero.lean#L168-L171

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_3c.hex_cf.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FinrankEqOfDimZero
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
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal IsRelevant relComps localMult chowDegree reduceMod divCycle)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.V
variable {Z : Scheme.{0}} {B : LB Z} {m : ℕ}
variable {κ : Type} [Field κ] {p : Z ⟶ Sp κ} {s : Fin m → B.Sec}

theorem P2M_ChowFormHeightComparison__CF_V_isComb_single_9270704c0dc5 {R : Type} [CommRing R] (p : Z ⟶ Sp R) (s : Fin m → B.Sec) (k : Fin m) :
    IsComb p s (Pi.single k 1) (s k) := by sorry

alias «ChowFormHeightComparison₂».«CF».«V».«isComb_single» := P2M_ChowFormHeightComparison__CF_V_isComb_single_9270704c0dc5
