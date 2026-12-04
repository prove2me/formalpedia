-- Prove2me | Theorems.hex_99.hex_04.Thm_GlobalTheory_CellMaj_bound_pt
-- name    : GlobalTheory.CellMaj.bound_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:13:38.492867+00:00
-- url     : https://prove2.me/theorems/99045721-d5fe-58d8-9daf-2db82ff04d11
-- title:
--   Cell Maj: bound pt
-- statement:
--   The Cell Maj construction uses the bound pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CellConv.lean#L126-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CellConv.lean#L126-L203

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CellDataExists
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellMaj
open Formalism.FourierDecayAlt

theorem GlobalTheory.CellMaj.bound_pt {k r : ℕ} (Bs : B.RealPlaceData k r ℂ ℂ) {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
    (hpos : 0 < Gf k r Bs.z Bs.z' γ) (hmono : C2.IsMonomial (Zhat k r Bs.z Bs.z' γ))
    {μR : Measure (Mt k r)} (hR : B.IsHaarOn (C6.Rset γ) μR) {M : ℝ} (hM0 : 0 ≤ M)
    (hI : Integrable (fun x : Mt k r => B.gN (Matrix.of x) ^ (-M)) μR) {b bN : ℝ} (hbN : 0 ≤ bN)
    (hMdef : M = b / ((5 * (r + 1) ^ 2 : ℕ) : ℝ) - 2 * bN) (h4 : 4 * bN ≤ b / ((5 * (r + 1) ^ 2 : ℕ) : ℝ)) :
    ∃ K : ℝ, ∀ p : B.SS k r, Bs.inSS p → P.Dx3.cut μR M p * pairMaj γ b p ≤
      K * (B.gN (Matrix.of p.1.2) ^ (-(b / ((5 * (r + 1) ^ 2 : ℕ) : ℝ) - 3 * bN)) * B.gN (Matrix.of p.2.2) ^ (-bN)) := by sorry
