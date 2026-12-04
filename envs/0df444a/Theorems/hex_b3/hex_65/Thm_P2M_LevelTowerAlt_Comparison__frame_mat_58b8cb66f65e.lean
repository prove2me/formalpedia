-- Prove2me | Theorems.hex_b3.hex_65.Thm_P2M_LevelTowerAlt_Comparison__frame_mat_58b8cb66f65e
-- name    : P2M_LevelTowerAlt_Comparison__frame_mat_58b8cb66f65e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:21.13854+00:00
-- url     : https://prove2.me/theorems/b365d1ee-ef20-55f3-8486-4b9174b8a7e7
-- title:
--   P2 M Level Tower Alt Comparison  frame mat 58b8cb66f65e: P2 M Level Tower Alt Comparison  frame mat 58b8cb66f65e
-- statement:
--   The P2 M Level Tower Alt Comparison  frame mat 58b8cb66f65e construction uses the P2 M Level Tower Alt Comparison  frame mat 58b8cb66f65e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ProdSqrtLead.lean#L117-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ProdSqrtLead.lean#L117-L140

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

theorem P2M_LevelTowerAlt_Comparison__frame_mat_58b8cb66f65e (A : Subring Ω) {b b' : Fin r → V} (hb' : LinearIndependent Ω b')
    (hs : Submodule.span A (Set.range b) = Submodule.span A (Set.range b')) :
    ∃ P : Matrix (Fin r) (Fin r) A, (∀ k, b' k = ∑ l, (P l k : Ω) • b l) ∧ IsUnit P.det := by sorry

alias «LevelTowerAlt».«Comparison₂».«frame_mat» := P2M_LevelTowerAlt_Comparison__frame_mat_58b8cb66f65e
