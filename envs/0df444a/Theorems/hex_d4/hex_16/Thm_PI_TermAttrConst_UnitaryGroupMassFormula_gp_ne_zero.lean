-- Prove2me | Theorems.hex_d4.hex_16.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_ne_zero
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.gp_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:27:37.98368+00:00
-- url     : https://prove2.me/theorems/d4168a81-2473-5b06-985a-f1f93d6642e7
-- title:
--   Unitary Group Mass Formula: gp ne zero
-- statement:
--   The Unitary Group Mass Formula construction uses the gp ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpLocPSubE.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpLocPSubE.lean#L27-L32

import Mathlib
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (p : Ideal (𝓞 E)) [p.IsPrime]

theorem PI.TermAttrConst.UnitaryGroupMassFormula.gp_ne_zero {s : 𝓞 E} (hs : s ∈ p.primeCompl) : algebraMap (𝓞 E) E s ≠ 0 := by sorry
