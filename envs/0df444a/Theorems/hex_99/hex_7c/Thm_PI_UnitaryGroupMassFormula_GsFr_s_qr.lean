-- Prove2me | Theorems.hex_99.hex_7c.Thm_PI_UnitaryGroupMassFormula_GsFr_s_qr
-- name    : PI.UnitaryGroupMassFormula.GsFr.s_qr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:58:05.079179+00:00
-- url     : https://prove2.me/theorems/997cc08a-50fc-51c9-acb9-9428e66c9b53
-- title:
--   Gs Fr: s qr
-- statement:
--   The Gs Fr construction uses the s qr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/LocBCore.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/LocBCore.lean#L17-L26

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

theorem PI.UnitaryGroupMassFormula.GsFr.s_qr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {m : ℕ}
    (H : Matrix (Fin m) (Fin m) ℂ) {u : E → Fin m → ℂ} {c : E → ℂ} (hu : Sm u s) (hc : Sm c s)
    (hc0 : ∀ x ∈ s, c x ≠ 0) : Sm (fun x => qr H (u x) (c x)) s := by sorry
