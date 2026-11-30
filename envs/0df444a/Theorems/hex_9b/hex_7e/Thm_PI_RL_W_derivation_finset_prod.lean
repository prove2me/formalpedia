-- Prove2me | Theorems.hex_9b.hex_7e.Thm_PI_RL_W_derivation_finset_prod
-- name    : PI.RL.W.derivation_finset_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T08:19:08.502847+00:00
-- url     : https://prove2.me/theorems/9b7e58f0-ed15-461c-81ab-1bb4e9d80a46
-- title:
--   W: derivation finset prod
-- statement:
--   The W construction uses the derivation finset prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RowDerivationChainRule/DetDer.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RowDerivationChainRule/DetDer.lean#L14-L27

import Mathlib
import Definitions.hex_24.hex_f7.Def_Formalism_PeriodIntegrals_RowLetter
import Definitions.hex_be.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowDerivationChainRule_DetDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open PI PI.RL PI.RL.W
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem PI.RL.W.derivation_finset_prod {ι : Type*} [DecidableEq ι] (D : Derivation R S S) (f : ι → S) (s : Finset ι) :
    D (∏ j ∈ s, f j) = ∑ i ∈ s, ∏ j ∈ s, Function.update f i (D (f i)) j := by sorry
