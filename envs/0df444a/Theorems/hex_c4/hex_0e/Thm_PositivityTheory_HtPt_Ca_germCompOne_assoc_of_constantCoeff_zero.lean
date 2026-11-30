-- Prove2me | Theorems.hex_c4.hex_0e.Thm_PositivityTheory_HtPt_Ca_germCompOne_assoc_of_constantCoeff_zero
-- name    : PositivityTheory.HtPt.Ca.germCompOne_assoc_of_constantCoeff_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:16:23.654272+00:00
-- url     : https://prove2.me/theorems/c40e4fa5-cd08-4a86-b1ba-4e75f9a2bbc2
-- title:
--   Ca: germ Comp One assoc of constant Coeff zero
-- statement:
--   The Ca construction uses the germ Comp One assoc of constant Coeff zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GermCompOneAssocOfConstantCoeffZero.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GermCompOneAssocOfConstantCoeffZero.lean#L91-L93

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}

theorem PositivityTheory.HtPt.Ca.germCompOne_assoc_of_constantCoeff_zero {n : ℕ} (φ : Pt R 1 d) {ψ : Pt R 1 d} (hψ : Z ψ) {a : Pt R n d} (ha : Z a) :
    comp1 (comp1 φ ψ) a = comp1 φ (comp1 ψ a) := by sorry
