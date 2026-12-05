-- Prove2me | Theorems.hex_af.hex_fe.Thm_P2M_ChowFormHeightComparison__CF_V_evaluation_algX_122673a25d02
-- name    : P2M_ChowFormHeightComparison__CF_V_evaluation_algX_122673a25d02
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:48:21.592169+00:00
-- url     : https://prove2.me/theorems/affe8953-f1f9-57ae-b86c-60517f12f7ac
-- title:
--   P2 M Chow Form Height Comparison  CF V evaluation alg X 122673a25d02: P2 M Chow Form Height Comparison  CF V evaluation alg X 122673a25d02
-- statement:
--   The P2 M Chow Form Height Comparison  CF V evaluation alg X 122673a25d02 construction uses the P2 M Chow Form Height Comparison  CF V evaluation alg X 122673a25d02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FinrankEqOfDimZero.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FinrankEqOfDimZero.lean#L94-L96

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

theorem P2M_ChowFormHeightComparison__CF_V_evaluation_algX_122673a25d02 {R : Type} [CommRing R] (p : Z ⟶ Sp R) {U : Z.Opens} (z : Z) (hz : z ∈ U) (r : R) :
    Z.evaluation U z hz (algX p U r) = Z.evaluation ⊤ z trivial (algX p ⊤ r) := by sorry

alias «ChowFormHeightComparison₂».«CF».«V».«evaluation_algX» := P2M_ChowFormHeightComparison__CF_V_evaluation_algX_122673a25d02
