-- Prove2me | Theorems.hex_8f.hex_a2.Thm_GlobalTheory_ShFam_PerDet_mult_of
-- name    : GlobalTheory.ShFam.PerDet.mult_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:31:52.161088+00:00
-- url     : https://prove2.me/theorems/8fa2567b-2456-5a58-a549-a7dc0c9bdd03
-- title:
--   Per Det: mult of
-- statement:
--   The Per Det construction uses the mult of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRelabelMatrix.lean#L91-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRelabelMatrix.lean#L91-L104

import Mathlib
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RelabBijective
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRelabelMatrix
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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.PerDet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.ShFam.PerDet.mult_of (Dw : Datum H) (τ : E →+* ℂ) (hτr : τ (H.rt : E) = H.rt0) :
    Dw.mult τ = Dw.p ∧ Dw.mult (conjEmb τ) = Dw.q ∧ conjEmb τ (H.rt : E) ≠ H.rt0 := by sorry
