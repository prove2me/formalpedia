-- Prove2me | Theorems.hex_65.hex_6a.Thm_Formalism_L2_FormalSeriesBounds_FunEq_coeff_triple_multiplication_single
-- name    : Formalism.L2.FormalSeriesBounds.FunEq.coeff_triple_multiplication_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:13:58.135254+00:00
-- url     : https://prove2.me/theorems/656af962-cf8d-5938-a482-35245d1079bd
-- title:
--   Fun Eq: coeff triple multiplication single
-- statement:
--   The Fun Eq construction uses the coeff triple multiplication single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IteratePderivTripleMultiplication.lean#L169-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IteratePderivTripleMultiplication.lean#L169-L184

import Definitions.hex_8a.hex_e6.Def_Formalism_LocalToGlobal_CharacterGerms_PderivTripleMultiplicationMaximal
import Definitions.hex_39.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_IteratePderivTripleMultiplication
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

theorem Formalism.L2.FormalSeriesBounds.FunEq.coeff_triple_multiplication_single (Y : FBChart C V O dd) (k i : Fin dd) (L : ℕ) :
    coeff (Finsupp.single ((0 : Fin 3), i) L) (m3 Y.B.G V.l k) =
      coeff (Finsupp.single ((0 : Fin 1), i) L) (mulL Y.B.G.F V.l k) := by sorry
