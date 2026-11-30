-- Prove2me | Theorems.hex_67.hex_99.Thm_PI_UnitaryGroupMassFormula_GsFr_locB_core
-- name    : PI.UnitaryGroupMassFormula.GsFr.locB_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:56:51.618957+00:00
-- url     : https://prove2.me/theorems/6799f54e-7656-5b5e-ba5f-0d97fa657b9f
-- title:
--   Gs Fr: loc B core
-- statement:
--   The Gs Fr construction uses the loc B core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/LocBCore.lean#L48-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/LocBCore.lean#L48-L131

import Definitions.hex_9b.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_SMulVec
import Definitions.hex_c4.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_LocBCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.GsFr.locB_core {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z')
    (nu' q : Fin (2 * r + k + 1) → ℂ) (S : B.Mat k r) (hq1 : herm (Hpk k r) q q = 1) (hq : q ∈ Wsp k r z')
    (hS : S ∈ UWset k r z') (hSq : S *ᵥ nu' = q) {g₀ : B.Mat k r} (hg₀ : g₀ ∈ B.GV k r)
    (hG₀ : 0 < Gf k r z z' g₀) (hre : (herm (Hpk k r) q (omS k r z z' g₀)).re ≤ 0) :
    ∃ (O : Set (B.Mat k r)) (bf : B.Mat k r → B.Mat k r),
        IsOpen O ∧ g₀ ∈ O ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bf O ∧
        ∀ g ∈ O, g ∈ B.GV k r → 0 < Gf k r z z' g →
          bf g ∈ UWset k r z' ∧ ∃ t : ℝ, 0 < t ∧ omW' k r z z' (g * bf g) = (t : ℂ) • nu' := by sorry
