-- Prove2me | Theorems.hex_89.hex_3a.Thm_GlobalTheory_MomentPinned_isLocallyConstant_toZModPow
-- name    : GlobalTheory.MomentPinned.isLocallyConstant_toZModPow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:56:21.934553+00:00
-- url     : https://prove2.me/theorems/893adf99-eeef-5699-864e-91aa962cd3ad
-- title:
--   Moment Pinned: is Locally Constant to ZMod Pow
-- statement:
--   The Moment Pinned construction uses the is Locally Constant to ZMod Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOnPadicIntOfEqOnNaturalsMoment.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOnPadicIntOfEqOnNaturalsMoment.lean#L10-L18

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_64.hex_42.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOnPadicIntOfEqOnNaturalsMoment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open GlobalTheory GlobalTheory.MomentPinned

theorem GlobalTheory.MomentPinned.isLocallyConstant_toZModPow {p : ℕ} [Fact p.Prime] (n : ℕ) :
    IsLocallyConstant (PadicInt.toZModPow (p := p) n) := by sorry
