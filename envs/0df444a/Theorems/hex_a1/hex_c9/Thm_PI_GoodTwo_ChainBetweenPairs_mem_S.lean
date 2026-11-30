-- Prove2me | Theorems.hex_a1.hex_c9.Thm_PI_GoodTwo_ChainBetweenPairs_mem_S
-- name    : PI.GoodTwo.ChainBetweenPairs.mem_S
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:42:34.074082+00:00
-- url     : https://prove2.me/theorems/a1c9f565-e295-4fb8-9ffb-1e88809d25d5
-- title:
--   Chain Between Pairs: mem S
-- statement:
--   The Chain Between Pairs construction uses the mem S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/ChainPB.lean#L133-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/ChainPB.lean#L133-L134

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

theorem PI.GoodTwo.ChainBetweenPairs.mem_S {L : PeriodPair} {π : ℂ} {i : ℕ} {z : ℂ} :
    z ∈ S L π i ↔ π * z ∈ L.lattice ∧ (2 : ℂ) ^ i * z ∈ L.lattice := by sorry
