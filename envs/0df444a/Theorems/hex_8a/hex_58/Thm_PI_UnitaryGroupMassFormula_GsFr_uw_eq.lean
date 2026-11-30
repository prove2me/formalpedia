-- Prove2me | Theorems.hex_8a.hex_58.Thm_PI_UnitaryGroupMassFormula_GsFr_uw_eq
-- name    : PI.UnitaryGroupMassFormula.GsFr.uw_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:03:17.197128+00:00
-- url     : https://prove2.me/theorems/8a58ef9c-ea29-5624-ae4b-7e3b65904386
-- title:
--   Gs Fr: uw eq
-- statement:
--   The Gs Fr construction uses the uw eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HermXGen.lean#L107-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HermXGen.lean#L107-L164

import Definitions.hex_26.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfIso
import Definitions.hex_0a.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PGsWitt
import Definitions.hex_dc.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermXGen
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
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.GsFr.uw_eq {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {nu : Fin (2 * r + k + 1) → ℂ} {U0 : Set (Fin (2 * r + k + 1) → ℂ)}
    (hnu : nu ∈ Wsp k r z) (hnu1 : herm (Hpk k r) nu nu = 1)
    (hU0 : ∀ u, u ∈ U0 ↔ u ∈ Wsp k r z ∧ herm (Hpk k r) u nu = 0)
    {h α : B.Mat k r} (hh : h ∈ UWset k r z) (hα : α ∈ UWset k r z)
    (hU : ∀ u ∈ U0, h *ᵥ u = α *ᵥ u) (hn : h *ᵥ nu = α *ᵥ nu) : h = α := by sorry
