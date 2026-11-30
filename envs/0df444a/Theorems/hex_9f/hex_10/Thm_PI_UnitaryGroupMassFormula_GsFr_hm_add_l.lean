-- Prove2me | Theorems.hex_9f.hex_10.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_add_l
-- name    : PI.UnitaryGroupMassFormula.GsFr.hm_add_l
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:33:13.226915+00:00
-- url     : https://prove2.me/theorems/9f1079f6-a83a-4293-a545-030a07b627d4
-- title:
--   Gs Fr: hm add l
-- statement:
--   The Gs Fr construction uses the hm add l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HmSelfRe.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HmSelfRe.lean#L15-L16

import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe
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
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)

theorem PI.UnitaryGroupMassFormula.GsFr.hm_add_l (x y w : Fin m → ℂ) : herm H (x + y) w = herm H x w + herm H y w := by sorry
