-- Prove2me | Theorems.hex_80.hex_c8.Thm_PositivityTheory_HtPt_Cb_germComp1_germComp1_eq_substitute
-- name    : PositivityTheory.HtPt.Cb.germComp1_germComp1_eq_substitute
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:07:18.423128+00:00
-- url     : https://prove2.me/theorems/80c8bd66-8c3a-594d-afe7-6eecfd927a4d
-- title:
--   Cb: germ Comp1 germ Comp1 eq substitute
-- statement:
--   The Cb construction uses the germ Comp1 germ Comp1 eq substitute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L93-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L93-L94

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ} {l m n : ℕ}

theorem PositivityTheory.HtPt.Cb.germComp1_germComp1_eq_substitute (φ : Pt R 1 d) {ψ : Pt R 1 d} {x : Pt R n d} (hψ : Z ψ) (hx : Z x) :
    comp1 (comp1 φ ψ) x = comp1 φ (comp1 ψ x) := by sorry
