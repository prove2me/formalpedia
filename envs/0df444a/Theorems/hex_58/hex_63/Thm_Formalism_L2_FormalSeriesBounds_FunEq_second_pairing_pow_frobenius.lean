-- Prove2me | Theorems.hex_58.hex_63.Thm_Formalism_L2_FormalSeriesBounds_FunEq_second_pairing_pow_frobenius
-- name    : Formalism.L2.FormalSeriesBounds.FunEq.second_pairing_pow_frobenius
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:35:37.714301+00:00
-- url     : https://prove2.me/theorems/58630db8-5341-527e-884c-72380994d9e6
-- title:
--   Fun Eq: second pairing pow frobenius
-- statement:
--   The Fun Eq construction uses the second pairing pow frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivTripleMultiplicationMaximal.lean#L165-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivTripleMultiplicationMaximal.lean#L165-L168

import Definitions.hex_29.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_TripleMultiplicationConstantCoeff
import Definitions.hex_8a.hex_e6.Def_Formalism_LocalToGlobal_CharacterGerms_PderivTripleMultiplicationMaximal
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
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]

theorem Formalism.L2.FormalSeriesBounds.FunEq.second_pairing_pow_frobenius (Y : FBChart C V O dd) : FrobD V (Y.B.ph2 ^ V.l) := by sorry
