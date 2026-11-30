-- Prove2me | Theorems.hex_c2.hex_a1.Thm_GlobalTheory_LieCovol_norm_det_eqMat_le
-- name    : GlobalTheory.LieCovol.norm_det_eqMat_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:31:07.661407+00:00
-- url     : https://prove2.me/theorems/c2a1b4e7-6fd3-5fde-b1ed-36a6a8b693b2
-- title:
--   Lie Covol: norm det eq Mat le
-- statement:
--   The Lie Covol construction uses the norm det eq Mat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L567-L605
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L567-L605

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LieCovol.norm_det_eqMat_le (φ : K →+* ℂ) (Z : Matrix (Fin N) (Fin N) K) (b : ℝ)
    (hb : ∀ (t : ℕ) (I J : Fin t → Fin N), ‖φ ((Z.submatrix I J).det)‖ ≤ b) (T : Finset (Fin N × Fin N))
    (hT : ∀ q ∈ T, q.1 < q.2) (e : T → {q : Fin N × Fin N // q.1 ≤ q.2}) :
    ‖φ ((eqMat Z T).submatrix e id).det‖ ^ 2 ≤ (4 * (N : ℝ) ^ 2 * max 1 b ^ 4) ^ N ^ 2 := by sorry
