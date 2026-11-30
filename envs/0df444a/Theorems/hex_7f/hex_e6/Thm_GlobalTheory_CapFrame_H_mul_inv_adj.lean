-- Prove2me | Theorems.hex_7f.hex_e6.Thm_GlobalTheory_CapFrame_H_mul_inv_adj
-- name    : GlobalTheory.CapFrame.H_mul_inv_adj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:22:54.9254+00:00
-- url     : https://prove2.me/theorems/7fe677ae-0519-4b4f-b380-208fdada8ccf
-- title:
--   Cap Frame: H mul inv adj
-- statement:
--   The Cap Frame construction uses the H mul inv adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameWConjMatrixUnits.lean#L112-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameWConjMatrixUnits.lean#L112-L120

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CapFrame
open Formalism.QuantumDeterminants
variable {k r : ℕ}
variable {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}

theorem GlobalTheory.CapFrame.H_mul_inv_adj (hU : gᴴ * Hpk k r * g = Hpk k r) : Hpk k r * (g⁻¹)ᴴ = g * Hpk k r := by sorry
