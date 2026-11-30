-- Prove2me | Theorems.hex_58.hex_eb.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_multiplication_first_only
-- name    : Formalism.L2.FormalSeriesBounds.FunEq.triple_multiplication_first_only
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:14:04.359037+00:00
-- url     : https://prove2.me/theorems/58eb1c3d-e257-5d59-8392-0fd9b69b8d5c
-- title:
--   Fun Eq: triple multiplication first only
-- statement:
--   The Fun Eq construction uses the triple multiplication first only property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IteratePderivTripleMultiplication.lean#L127-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IteratePderivTripleMultiplication.lean#L127-L135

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

theorem Formalism.L2.FormalSeriesBounds.FunEq.triple_multiplication_first_only (Y : FBChart C V O dd) (k : Fin dd) (p : Fin 3 × Fin dd →₀ ℕ) (s : Fin 3 × Fin dd)
    (hs : s.1 ≠ 0) (hp : p s ≠ 0) : coeff p (m3 Y.B.G V.l k) = 0 := by sorry
