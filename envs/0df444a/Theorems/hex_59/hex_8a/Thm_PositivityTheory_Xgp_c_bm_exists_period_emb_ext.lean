-- Prove2me | Theorems.hex_59.hex_8a.Thm_PositivityTheory_Xgp_c_bm_exists_period_emb_ext
-- name    : PositivityTheory.Xgp.c_bm_exists_period.emb_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:46:18.234149+00:00
-- url     : https://prove2.me/theorems/598ad136-4e60-58e8-ad92-91a719b507f9
-- title:
--   c bm exists period: emb ext
-- statement:
--   The c bm exists period construction uses the emb ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/FamilyPeriod.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/FamilyPeriod.lean#L21-L22

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_4c.hex_b4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsDerivAt0Congr
import Definitions.hex_79.hex_b3.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_DerivZero
import Definitions.hex_9c.hex_20.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsSumframe
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_e4.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PairSumFrameAtPointStatement
import Definitions.hex_b6.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixChangeFrameStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_14.hex_5b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_FamilyPeriod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_period
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}

theorem PositivityTheory.Xgp.c_bm_exists_period.emb_ext {σ σ' : E →+* ℂ} (h : ∀ t : 𝓞 E, σ t = σ' t) : σ = σ' := by sorry
