-- Prove2me | Theorems.hex_52.hex_04.Thm_GlobalTheory_CapFrame_frame_support
-- name    : GlobalTheory.CapFrame.frame_support
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:36:12.186144+00:00
-- url     : https://prove2.me/theorems/52040acd-7712-51e0-8dbf-95cf81b22e24
-- title:
--   Cap Frame: frame support
-- statement:
--   The Cap Frame construction uses the frame support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameWConjMatrixUnits.lean#L259-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameWConjMatrixUnits.lean#L259-L268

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
variable {z : Fin (2 * r + k + 1) → ℂ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}

theorem GlobalTheory.CapFrame.frame_support (hg : PI.UpqRep.IsFrameW k r z g) (a b : Fin (2 * r + k + 1)) (hab : a < b)
    (h : ¬ (r ≤ a.val ∧ b.val ≤ r + k)) (i j : Fin (2 * r + k + 1))
    (hij : ¬ (i < j ∧ ¬ (r ≤ i.val ∧ j.val ≤ r + k))) :
    (g * Matrix.single a b (1 : ℂ) * g⁻¹) i j = 0 := by sorry
