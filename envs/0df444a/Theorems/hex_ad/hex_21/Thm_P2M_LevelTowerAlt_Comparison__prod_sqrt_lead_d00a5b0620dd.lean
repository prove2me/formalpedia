-- Prove2me | Theorems.hex_ad.hex_21.Thm_P2M_LevelTowerAlt_Comparison__prod_sqrt_lead_d00a5b0620dd
-- name    : P2M_LevelTowerAlt_Comparison__prod_sqrt_lead_d00a5b0620dd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:56.020674+00:00
-- url     : https://prove2.me/theorems/ad21f7ba-9f16-5072-8e14-362fee993239
-- title:
--   P2 M Level Tower Alt Comparison  prod sqrt lead d00a5b0620dd: P2 M Level Tower Alt Comparison  prod sqrt lead d00a5b0620dd
-- statement:
--   The P2 M Level Tower Alt Comparison  prod sqrt lead d00a5b0620dd construction uses the P2 M Level Tower Alt Comparison  prod sqrt lead d00a5b0620dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ProdSqrtLead.lean#L142-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ProdSqrtLead.lean#L142-L153

import Mathlib
import Definitions.hex_3f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtension
import Definitions.hex_ea.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptIsoCompare
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_a5.hex_33.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_GenOfUnit
import Definitions.hex_7a.hex_bd.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ProdSqrtLead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Cmp
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {Ω : Type} [Field Ω] {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}

theorem P2M_LevelTowerAlt_Comparison__prod_sqrt_lead_d00a5b0620dd {Γ : Matrix (Fin r) (Fin r) ℂ} (h : Γ.PosDef) :
    ∏ k : Fin r, Real.sqrt (leadMinor Γ (k + 1) / leadMinor Γ k) = Real.sqrt Γ.det.re := by sorry

alias «LevelTowerAlt».«Comparison₂».«prod_sqrt_lead» := P2M_LevelTowerAlt_Comparison__prod_sqrt_lead_d00a5b0620dd
