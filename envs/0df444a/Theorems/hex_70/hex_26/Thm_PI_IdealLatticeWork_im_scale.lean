-- Prove2me | Theorems.hex_70.hex_26.Thm_PI_IdealLatticeWork_im_scale
-- name    : PI.IdealLatticeWork.im_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T08:06:54.587863+00:00
-- url     : https://prove2.me/theorems/7026aa33-ca37-58f8-9169-9ea46ef00c30
-- title:
--   Ideal Lattice Work: im scale
-- statement:
--   The Ideal Lattice Work construction uses the im scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IdealLatticeBasis/Assemble.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IdealLatticeBasis/Assemble.lean#L24-L28

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Formalism_PeriodIntegrals_IdealLattice
import Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_AreaLat
import Definitions.hex_9e.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdealLatticeBasis_IdealBasisAlt
import Definitions.hex_3f.hex_4b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AreaLat
import Definitions.hex_54.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdealLatticeBasis_Assemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PI PI.IdealLatticeWork

theorem PI.IdealLatticeWork.im_scale (δ x y : ℂ) :
    ((starRingEnd ℂ) (δ * x) * (δ * y)).im = ‖δ‖ ^ 2 * ((starRingEnd ℂ) x * y).im := by sorry
