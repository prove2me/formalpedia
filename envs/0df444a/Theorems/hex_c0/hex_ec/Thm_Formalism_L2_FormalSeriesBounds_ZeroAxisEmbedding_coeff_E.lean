-- Prove2me | Theorems.hex_c0.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_ZeroAxisEmbedding_coeff_E
-- name    : Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding.coeff_E
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:24:27.436373+00:00
-- url     : https://prove2.me/theorems/c0ecb2b6-7d18-5382-a920-6a0ced3f0e63
-- title:
--   Zero Axis Embedding: coeff E
-- statement:
--   The Zero Axis Embedding construction uses the coeff E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroMultiplicationPair.lean#L66-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroMultiplicationPair.lean#L66-L99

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

theorem Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding.coeff_E (G : PS C 2 dd) (μ : Fin 1 × Fin dd →₀ ℕ) :
    MvPowerSeries.coeff μ (ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) G) = MvPowerSeries.coeff (io0 μ) G := by sorry
