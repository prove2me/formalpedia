-- Prove2me | Theorems.hex_4b.hex_a0.Thm_P2M_ChowFormHeightComparison__CF_PullbackComparison_surj_appLE_50288c523631
-- name    : P2M_ChowFormHeightComparison__CF_PullbackComparison_surj_appLE_50288c523631
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:41:05.657602+00:00
-- url     : https://prove2.me/theorems/4ba0b299-ff53-5a2c-bc6c-9b04d0eadf6d
-- title:
--   P2 M Chow Form Height Comparison  CF Pullback Comparison surj app LE 50288c523631: P2 M Chow Form Height Comparison  CF Pullback Comparison surj app LE 50288c523631
-- statement:
--   The P2 M Chow Form Height Comparison  CF Pullback Comparison surj app LE 50288c523631 construction uses the P2 M Chow Form Height Comparison  CF Pullback Comparison surj app LE 50288c523631 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ResGAppLE.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ResGAppLE.lean#L35-L39

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_9d.hex_08.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ResGAppLE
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
open ChowFormHeightComparison₂.CF.PullbackComparison
variable {Y Z : Scheme.{0}} (i : Y ⟶ Z)

theorem P2M_ChowFormHeightComparison__CF_PullbackComparison_surj_appLE_50288c523631 [IsClosedImmersion i] {U : Z.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (e : V = i ⁻¹ᵁ U) :
    Function.Surjective (i.appLE U V e.le).hom := by sorry

alias «ChowFormHeightComparison₂».«CF».«PullbackComparison».«surj_appLE» := P2M_ChowFormHeightComparison__CF_PullbackComparison_surj_appLE_50288c523631
