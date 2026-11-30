-- Prove2me | Theorems.hex_d8.hex_4e.Thm_PositivityTheory_KB_MomentRationality_Cz_Red_local_decomp
-- name    : PositivityTheory.KB.MomentRationality.Cz.Red.local_decomp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:24:04.733164+00:00
-- url     : https://prove2.me/theorems/d84ebab3-f962-578b-afcd-2cc11060757c
-- title:
--   Red: local decomp
-- statement:
--   The Red construction uses the local decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/LocalDecomp.lean#L9-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/LocalDecomp.lean#L9-L258

import Definitions.hex_5b.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_DdMemUnitary
import Definitions.hex_f3.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_LocalDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Red

theorem PositivityTheory.KB.MomentRationality.Cz.Red.local_decomp {ι : Type*} [Fintype ι] [Nonempty ι] {N : ℕ} (hN : 1 ≤ N) {M t : ℝ} (hM : 0 < M)
    (ht : 0 < t) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i) (hrt : ∀ i j : Fin N, (j : ℕ) = i + 1 → t * r j ≤ r i)
    (a : ι → ℂ) (b k : ι → Matrix (Fin N) (Fin N) ℂ) (hb : ∀ w, (b w).BlockTriangular id)
    (hbM : ∀ w i j, ‖b w i j‖ ≤ M) (hbm : ∀ w i, M⁻¹ ≤ ‖b w i i‖)
    (hk : ∀ w, k w ∈ unitaryGroup (Fin N) ℂ)
    (hdet : ∀ w, (a w • (b w * diagonal (fun i => ((r i : ℝ) : ℂ)) * k w)).det = 1) :
    ∃ (p k' : ι → Matrix (Fin N) (Fin N) ℂ) (s : Fin N → ℝ), ∑ i, s i = 0 ∧
      (∀ i j : Fin N, (j : ℕ) = i + 1 → s j ≤ s i + (4 * Real.log M - Real.log t)) ∧
      (∀ w, (p w).BlockTriangular id) ∧ (∀ w i j, ‖p w i j‖ ≤ Real.exp (4 * Real.log M)) ∧
      (∀ w i, Real.exp (-(4 * Real.log M)) ≤ ‖p w i i‖) ∧ (∀ i, ∏ w, ‖p w i i‖ = 1) ∧
      (∀ w, (p w).det = 1) ∧ (∀ w, k' w ∈ unitaryGroup (Fin N) ℂ) ∧ (∀ w, (k' w).det = 1) ∧
      ∀ w, a w • (b w * diagonal (fun i => ((r i : ℝ) : ℂ)) * k w) =
        p w * diagonal (fun i => ((Real.exp (s i) : ℝ) : ℂ)) * k' w := by sorry
