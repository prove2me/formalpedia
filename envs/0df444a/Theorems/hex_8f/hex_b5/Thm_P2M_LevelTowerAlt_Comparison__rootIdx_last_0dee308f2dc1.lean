-- Prove2me | Theorems.hex_8f.hex_b5.Thm_P2M_LevelTowerAlt_Comparison__rootIdx_last_0dee308f2dc1
-- name    : P2M_LevelTowerAlt_Comparison__rootIdx_last_0dee308f2dc1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:55.492149+00:00
-- url     : https://prove2.me/theorems/8fb59977-16d3-5581-9eeb-bdffe2cd5dff
-- title:
--   P2 M Level Tower Alt Comparison  root Idx last 0dee308f2dc1: P2 M Level Tower Alt Comparison  root Idx last 0dee308f2dc1
-- statement:
--   The P2 M Level Tower Alt Comparison  root Idx last 0dee308f2dc1 construction uses the P2 M Level Tower Alt Comparison  root Idx last 0dee308f2dc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/RootIdxLast.lean#L109-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/RootIdxLast.lean#L109-L116

import Definitions.hex_7a.hex_bd.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ProdSqrtLead
import Definitions.hex_69.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DetLatticeFlagTensorStatement
import Definitions.hex_84.hex_75.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RootIdxLast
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ} {Ω : Type} [Field Ω]
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}

theorem P2M_LevelTowerAlt_Comparison__rootIdx_last_0dee308f2dc1 (a : CMType H × Fin D.q) : HodgeCpt.rootIdx D (lastRoot D a) = ⟨.inr a.1, a.2⟩ := by sorry

alias «LevelTowerAlt».«Comparison₂».«rootIdx_last» := P2M_LevelTowerAlt_Comparison__rootIdx_last_0dee308f2dc1
