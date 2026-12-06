-- Prove2me | Theorems.hex_8e.hex_bb.Thm_Formalism_L2_FormalSeriesBounds_ZeroAxisEmbedding_curve_coefficient_linear_term
-- name    : Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding.curve_coefficient_linear_term
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:14:49.763753+00:00
-- url     : https://prove2.me/theorems/8ebbf375-4135-5b56-a7cb-b95075e03684
-- title:
--   Zero Axis Embedding: curve coefficient linear term
-- statement:
--   The Zero Axis Embedding construction uses the curve coefficient linear term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroMultiplicationPair.lean#L361-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroMultiplicationPair.lean#L361-L499

import Definitions.hex_3f.hex_0d.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingCore
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_1d.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationPair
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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding.curve_coefficient_linear_term (Y : FBChart C V O dd) {γ : Fin dd → PowerSeries C} (hγ : IsCv V γ) {U : Fin dd → C}
    (hL : Y.LgLin γ U) (v : Fin dd → C) (hv : ∀ i, V.Ge 0 (v i)) :
    V.MM ((V.l : C) * PowerSeries.coeff V.l (alongCv γ (un1 (Y.sgP v))) - Y.aLin U v) := by sorry
