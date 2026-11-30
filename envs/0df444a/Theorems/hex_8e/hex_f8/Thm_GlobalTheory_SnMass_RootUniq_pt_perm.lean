-- Prove2me | Theorems.hex_8e.hex_f8.Thm_GlobalTheory_SnMass_RootUniq_pt_perm
-- name    : GlobalTheory.SnMass.RootUniq.pt_perm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:21:03.973708+00:00
-- url     : https://prove2.me/theorems/8ef8b041-c46b-52bb-b21f-17424e532ee7
-- title:
--   Root Uniq: pt perm
-- statement:
--   The Root Uniq construction uses the pt perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L98-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L98-L112

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq

theorem GlobalTheory.SnMass.RootUniq.pt_perm {m : ℕ} (p : Point ℂ m) : ∃ σ : Fin m → Fin m, (∀ a, σ (σ a) = a) ∧
    (∀ a, blockIdx p.1 (σ a).val = blockIdx p.1 a.val) ∧ (∀ a, ptMat p a (σ a) ≠ 0) ∧
    (∀ a b, b ≠ σ a → ptMat p a b = 0) ∧
    (∀ (U : Matrix (Fin m) (Fin m) ℂ) a d, (ptMat p * U) a d = ptMat p a (σ a) * U (σ a) d) ∧
    (∀ (L : Matrix (Fin m) (Fin m) ℂ) a d, (L * ptMat p) a d = L a (σ d) * ptMat p d (σ d)) := by sorry
