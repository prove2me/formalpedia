-- Prove2me | Theorems.hex_68.hex_6d.Thm_PI_UnitaryGroupMassFormula_GsFr_fix_X
-- name    : PI.UnitaryGroupMassFormula.GsFr.fix_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:56:31.713881+00:00
-- url     : https://prove2.me/theorems/686d0354-0602-5840-a576-bec2d7f3674e
-- title:
--   Gs Fr: fix X
-- statement:
--   The Gs Fr construction uses the fix X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HermXGen.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HermXGen.lean#L97-L105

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

theorem PI.UnitaryGroupMassFormula.GsFr.fix_X {g : B.Mat k r} (hg : ∀ a : Fin r, g *ᵥ bvec (eI k r a) = bvec (eI k r a)) {x : Fin (2 * r + k + 1) → ℂ}
    (hx : x ∈ Xsp k r) : g *ᵥ x = x := by sorry
