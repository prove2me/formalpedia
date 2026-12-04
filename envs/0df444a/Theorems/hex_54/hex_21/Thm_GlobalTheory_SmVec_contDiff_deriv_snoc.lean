-- Prove2me | Theorems.hex_54.hex_21.Thm_GlobalTheory_SmVec_contDiff_deriv_snoc
-- name    : GlobalTheory.SmVec.contDiff_deriv_snoc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:59:00.120265+00:00
-- url     : https://prove2.me/theorems/542161f7-78e8-5cfb-b564-84b8b8fe59c7
-- title:
--   Sm Vec: cont Diff deriv snoc
-- statement:
--   The Sm Vec construction uses the cont Diff deriv snoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfInnerSmooth.lean#L111-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfInnerSmooth.lean#L111-L122

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Theorems.hex_d9.hex_2e.Thm_GlobalTheory_MultMem_contDiff_deriv_snoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants Matrix
open scoped ContDiff InnerProductSpace Topology
open GlobalTheory GlobalTheory.SmVec
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.SmVec.contDiff_deriv_snoc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {F : (Fin (k + 1) → ℝ) → E}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ fun t : Fin k → ℝ => deriv (fun s : ℝ => F (Fin.snoc t s)) 0 := by sorry
