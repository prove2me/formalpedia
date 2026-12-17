-- Prove2me | Theorems.hex_78.hex_3b.Thm_GlobalTheory_CompanionTheory_Hodge_finCohSt_of_cmpSt
-- name    : GlobalTheory.CompanionTheory.Hodge.finCohSt_of_cmpSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:08:29.225482+00:00
-- url     : https://prove2.me/theorems/783bf452-1ec2-540b-b9de-d4335de1081d
-- title:
--   Hodge: fin Coh St of cmp St
-- statement:
--   The Hodge construction uses the fin Coh St of cmp St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinCohStOfCmpSt.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinCohStOfCmpSt.lean#L9-L20

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ba.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProjOverOfIsProjOverBase
import Definitions.hex_d0.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinCohStOfCmpSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge

theorem GlobalTheory.CompanionTheory.Hodge.finCohSt_of_cmpSt : CmpSt → FinCohSt := by sorry
