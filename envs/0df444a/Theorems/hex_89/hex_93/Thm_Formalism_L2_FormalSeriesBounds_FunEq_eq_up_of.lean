-- Prove2me | Theorems.hex_89.hex_93.Thm_Formalism_L2_FormalSeriesBounds_FunEq_eq_up_of
-- name    : Formalism.L2.FormalSeriesBounds.FunEq.eq_up_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:27:16.914766+00:00
-- url     : https://prove2.me/theorems/89933e72-0b67-5c1e-8adf-398449246e55
-- title:
--   Fun Eq: eq up of
-- statement:
--   The Fun Eq construction uses the eq up of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IndexRaiseFirst.lean#L134-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IndexRaiseFirst.lean#L134-L145

import Definitions.hex_9e.hex_44.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroRestrictPoints
import Definitions.hex_f5.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_IndexRaiseFirst
import Theorems.hex_b6.hex_1c.Thm_Formalism_L2_FormalSeriesBounds_FunEq_up_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.FunEq.eq_up_of {p : Fin 3 × Fin dd →₀ ℕ} (hp : ∀ j, p ((0 : Fin 3), j) = 0) :
    (Finsupp.comapDomain (up 2) p ((up_inj 2).injOn)).mapDomain (up 2) = p := by sorry
