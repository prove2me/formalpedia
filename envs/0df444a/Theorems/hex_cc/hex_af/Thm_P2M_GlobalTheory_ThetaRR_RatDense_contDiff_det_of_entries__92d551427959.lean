-- Prove2me | Theorems.hex_cc.hex_af.Thm_P2M_GlobalTheory_ThetaRR_RatDense_contDiff_det_of_entries__92d551427959
-- name    : P2M_GlobalTheory_ThetaRR_RatDense_contDiff_det_of_entries__92d551427959
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:28:19.318676+00:00
-- url     : https://prove2.me/theorems/ccaf1746-87b5-5729-aa04-5ff1e2cc38ef
-- title:
--   P2 M Global Theory Theta RR Rat Dense cont Diff det of entries  92d551427959: P2 M Global Theory Theta RR Rat Dense cont Diff det of entries  92d551427959
-- statement:
--   The P2 M Global Theory Theta RR Rat Dense cont Diff det of entries  92d551427959 construction uses the P2 M Global Theory Theta RR Rat Dense cont Diff det of entries  92d551427959 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvarianceRationalToRealSymplectic.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvarianceRationalToRealSymplectic.lean#L47-L53

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
import Definitions.hex_e1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvarianceRationalToRealSymplectic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaRR GlobalTheory.ThetaRR.RatDense
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Sp Sp.mat den moeb)
variable {g : ℕ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {m : ℕ}

theorem P2M_GlobalTheory_ThetaRR_RatDense_contDiff_det_of_entries__92d551427959 {M : X → Matrix (Fin m) (Fin m) ℂ}
    (h : ∀ i j, ContDiff ℂ ∞ fun x => M x i j) : ContDiff ℂ ∞ fun x => (M x).det := by sorry

alias «GlobalTheory».«ThetaRR».«RatDense».«contDiff_det_of_entries'» := P2M_GlobalTheory_ThetaRR_RatDense_contDiff_det_of_entries__92d551427959
