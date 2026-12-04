-- Prove2me | Theorems.hex_49.hex_a6.Thm_GlobalTheory_FamSmooth_contDiff_succ_of_partials
-- name    : GlobalTheory.FamSmooth.contDiff_succ_of_partials
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:45:09.685526+00:00
-- url     : https://prove2.me/theorems/49a65c33-fea1-5aa2-a9fc-7c05d2d6724f
-- title:
--   Fam Smooth: cont Diff succ of partials
-- statement:
--   The Fam Smooth construction uses the cont Diff succ of partials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmoothVecHeadOfDerivativeFamily.lean#L137-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmoothVecHeadOfDerivativeFamily.lean#L137-L144

import Mathlib
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Definitions.hex_6e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVecHeadOfDerivativeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
open scoped ContDiff
open GlobalTheory GlobalTheory.FamSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem GlobalTheory.FamSmooth.contDiff_succ_of_partials {k : ℕ} (m : ℕ) (F : (Fin k → ℝ) → E) (d : Fin k → (Fin k → ℝ) → E)
    (hd : ∀ i t, HasDerivAt (fun s : ℝ => F (Function.update t i s)) (d i t) (t i))
    (hc : ∀ i, ContDiff ℝ m (d i)) : ContDiff ℝ (m + 1) F := by sorry
