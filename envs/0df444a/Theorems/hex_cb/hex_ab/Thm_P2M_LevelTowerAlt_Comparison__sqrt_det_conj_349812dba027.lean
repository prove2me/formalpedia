-- Prove2me | Theorems.hex_cb.hex_ab.Thm_P2M_LevelTowerAlt_Comparison__sqrt_det_conj_349812dba027
-- name    : P2M_LevelTowerAlt_Comparison__sqrt_det_conj_349812dba027
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:36.301875+00:00
-- url     : https://prove2.me/theorems/cbab1cba-edf6-522e-a7eb-e5aa37fafca3
-- title:
--   P2 M Level Tower Alt Comparison  sqrt det conj 349812dba027: P2 M Level Tower Alt Comparison  sqrt det conj 349812dba027
-- statement:
--   The P2 M Level Tower Alt Comparison  sqrt det conj 349812dba027 construction uses the P2 M Level Tower Alt Comparison  sqrt det conj 349812dba027 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ProdSqrtLead.lean#L155-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ProdSqrtLead.lean#L155-L162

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

theorem P2M_LevelTowerAlt_Comparison__sqrt_det_conj_349812dba027 (Γ C : Matrix (Fin r) (Fin r) ℂ) :
    Real.sqrt (Cᴴ * Γ * C).det.re = ‖C.det‖ * Real.sqrt Γ.det.re := by sorry

alias «LevelTowerAlt».«Comparison₂».«sqrt_det_conj» := P2M_LevelTowerAlt_Comparison__sqrt_det_conj_349812dba027
