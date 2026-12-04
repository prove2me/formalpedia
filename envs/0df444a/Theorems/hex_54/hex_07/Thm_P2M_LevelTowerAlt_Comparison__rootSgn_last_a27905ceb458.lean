-- Prove2me | Theorems.hex_54.hex_07.Thm_P2M_LevelTowerAlt_Comparison__rootSgn_last_a27905ceb458
-- name    : P2M_LevelTowerAlt_Comparison__rootSgn_last_a27905ceb458
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:59.179371+00:00
-- url     : https://prove2.me/theorems/54070541-5ef6-5dcb-ae95-b7cfbef82303
-- title:
--   P2 M Level Tower Alt Comparison  root Sgn last a27905ceb458: P2 M Level Tower Alt Comparison  root Sgn last a27905ceb458
-- statement:
--   The P2 M Level Tower Alt Comparison  root Sgn last a27905ceb458 construction uses the P2 M Level Tower Alt Comparison  root Sgn last a27905ceb458 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/RootIdxLast.lean#L118-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/RootIdxLast.lean#L118-L119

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

theorem P2M_LevelTowerAlt_Comparison__rootSgn_last_a27905ceb458 (a : CMType H × Fin D.q) : HodgeCpt.rootSgn D (lastRoot D a) = -1 := by sorry

alias «LevelTowerAlt».«Comparison₂».«rootSgn_last» := P2M_LevelTowerAlt_Comparison__rootSgn_last_a27905ceb458
