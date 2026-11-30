-- Prove2me | Theorems.hex_5b.hex_e8.Thm_PI_VolStabS_continuous_sizeTup
-- name    : PI.VolStabS.continuous_sizeTup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:03:19.758382+00:00
-- url     : https://prove2.me/theorems/5be8cfa8-30fc-5019-b1d6-1c6c2f3f37d0
-- title:
--   Vol Stab S: continuous size Tup
-- statement:
--   The Vol Stab S construction uses the continuous size Tup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/SWeqOm.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/SWeqOm.lean#L26-L30

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_05.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SWeqOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem PI.VolStabS.continuous_sizeTup {d M n : ℕ} (b : Module.Basis (Fin d) F E) :
    Continuous (sizeTup (M := M) (n := n) b) := by sorry
