-- Prove2me | Theorems.hex_70.hex_7f.Thm_GlobalTheory_CapFrame_ell_neg_smul
-- name    : GlobalTheory.CapFrame.ell_neg_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:36:17.502036+00:00
-- url     : https://prove2.me/theorems/707f68f1-d0d1-53fe-bd05-106a9171244a
-- title:
--   Cap Frame: ell neg smul
-- statement:
--   The Cap Frame construction uses the ell neg smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameWConjMatrixUnits.lean#L170-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameWConjMatrixUnits.lean#L170-L178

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

theorem GlobalTheory.CapFrame.ell_neg_smul (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ)
    (X : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    ell k r z (-(c • X)) = -(c * ell k r z X) := by sorry
