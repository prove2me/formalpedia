-- Prove2me | Theorems.hex_4b.hex_a9.Thm_GlobalTheory_KummerMove_tilt_step
-- name    : GlobalTheory.KummerMove.tilt_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:57.05528+00:00
-- url     : https://prove2.me/theorems/4ba9f738-3d75-59ac-be07-74dc871de79c
-- title:
--   Kummer Move: tilt step
-- statement:
--   The Kummer Move construction uses the tilt step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisElementMovingTiltedUniformizer.lean#L78-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisElementMovingTiltedUniformizer.lean#L78-L100

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_60.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowRamifiedUniformizerFieldZpow
import Definitions.hex_8c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElementMovingTiltedUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.KummerMove
variable {l : ℕ} [hl : Fact l.Prime]
variable {e : ℕ} [NeZero e]

theorem GlobalTheory.KummerMove.tilt_step (ϖ : PiSys l e) (g : GQ l) (h0 : g (ϖ.seq 0) = ϖ.seq 0)
    (hroot : ∀ (n : ℕ) (y : Om l), y ^ l ^ n = 1 → g y = y) (hmove : ∃ n, g (ϖ.seq n) ≠ ϖ.seq n) :
    ∃ (ε : OCb l) (c : ℕ), IsEps ε ∧ c ≠ 0 ∧ ∀ k : ℕ, ϖ.kummer (g ^ k) = ε ^ (c * k) := by sorry
