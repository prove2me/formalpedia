-- Prove2me | Theorems.hex_7f.hex_73.Thm_PositivityTheory_PrwZar_zarhinStatement_of_dual_cube_qiR
-- name    : PositivityTheory.PrwZar.zarhinStatement_of_dual_cube_qiR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:54:19.446331+00:00
-- url     : https://prove2.me/theorems/7f73237f-bbc6-5553-9b7b-c38c2d10d8f2
-- title:
--   Prw Zar: zarhin Statement of dual cube qi R
-- statement:
--   The Prw Zar construction uses the zarhin Statement of dual cube qi R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ZarhinTrick/ZarhinStatementOfDualCubeQiR.lean#L45-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ZarhinTrick/ZarhinStatementOfDualCubeQiR.lean#L45-L66

import Mathlib
import Definitions.hex_9f.hex_ec.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_PolQuasiInverse
import Definitions.hex_7b.hex_99.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_OneCompPrj
import Definitions.hex_64.hex_f7.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_IsLBZb
import Definitions.hex_88.hex_94.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_FibLam
import Definitions.hex_7c.hex_b8.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_KLiftSqToBase
import Definitions.hex_aa.hex_af.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_FibAmple
import Definitions.hex_47.hex_4e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_ExistsQuat
import Definitions.hex_95.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelAmpleOfCls
import Definitions.hex_c9.hex_df.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiDefs
import Definitions.hex_53.hex_c7.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiIsMonHomIdPow
import Definitions.hex_62.hex_cb.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_ZarhinStatementOfDualCubeQiR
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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase (IsPrincipalPol sqToBase toBase)
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.PrwZar
open GlobalTheory.CompanionTheory.Hypotheses₂.Zarhin

theorem PositivityTheory.PrwZar.zarhinStatement_of_dual_cube_qiR (hD : GlobalTheory.Published.DualAbelianScheme) (hC : GlobalTheory.Published.CubeTheorem)
    (hQ : QuasiInverseR) : GlobalTheory.CompanionTheory.Ar.GR.ZarhinStatement := by sorry
