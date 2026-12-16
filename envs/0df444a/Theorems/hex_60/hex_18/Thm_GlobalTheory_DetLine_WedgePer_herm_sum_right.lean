-- Prove2me | Theorems.hex_60.hex_18.Thm_GlobalTheory_DetLine_WedgePer_herm_sum_right
-- name    : GlobalTheory.DetLine.WedgePer.herm_sum_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:39:54.800125+00:00
-- url     : https://prove2.me/theorems/601846e2-46c0-5c8f-baf0-ce0b860d96d9
-- title:
--   Wedge Per: herm sum right
-- statement:
--   The Wedge Per construction uses the herm sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerValMulWedgeCoord.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerValMulWedgeCoord.lean#L48-L51

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_78.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomologyWedgeCoordinateNonzero
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExact
import Definitions.hex_e6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerValMulWedgeCoord
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open scoped Matrix
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.WedgePer
open GlobalTheory.DetLine.WedgeCoord GlobalTheory.ShFam.HodgeSeq

theorem GlobalTheory.DetLine.WedgePer.herm_sum_right {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) {L : Type} [Fintype L] (u : Fin g → ℂ)
    (W : L → Fin g → ℂ) (v : L → ℂ) :
    herm Hm u (∑ w, v w • W w) = ∑ w, herm Hm u (W w) * starRingEnd ℂ (v w) := by sorry
