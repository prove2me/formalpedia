-- Prove2me | Theorems.hex_5f.hex_f6.Thm_PI_GoodTwo_ChainBetweenPairs_half_mem
-- name    : PI.GoodTwo.ChainBetweenPairs.half_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:42:40.213531+00:00
-- url     : https://prove2.me/theorems/5ff6a838-cc8b-4ee4-bd5a-536166592fe9
-- title:
--   Chain Between Pairs: half mem
-- statement:
--   The Chain Between Pairs construction uses the half mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/ChainPB.lean#L62-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/ChainPB.lean#L62-L71

import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_f8.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPA
import Definitions.hex_5c.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.GoodTwo PI.GoodTwo.ChainBetweenPairs
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.F (scalePair MulStable)

theorem PI.GoodTwo.ChainBetweenPairs.half_mem (L : PeriodPair) (w : ℂ) (p q : ℤ) (hw : (p : ℂ) * L.ω₁ + q * L.ω₂ = 2 * w)
    (h : (p : ZMod 2) = 0 ∧ (q : ZMod 2) = 0) : w ∈ L.lattice := by sorry
