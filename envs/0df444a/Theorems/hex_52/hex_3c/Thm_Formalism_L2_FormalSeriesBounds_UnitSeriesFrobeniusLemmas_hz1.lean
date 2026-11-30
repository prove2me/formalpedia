-- Prove2me | Theorems.hex_52.hex_3c.Thm_Formalism_L2_FormalSeriesBounds_UnitSeriesFrobeniusLemmas_hz1
-- name    : Formalism.L2.FormalSeriesBounds.UnitSeriesFrobeniusLemmas.hz1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:30:46.329133+00:00
-- url     : https://prove2.me/theorems/523c58f8-5267-533f-8a98-0b3454dc601d
-- title:
--   Unit Series Frobenius Lemmas: hz1
-- statement:
--   The Unit Series Frobenius Lemmas construction uses the hz1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroMultiplicationEval.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroMultiplicationEval.lean#L29-L29

import Definitions.hex_59.hex_6d.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinatePointConstantCoeff
import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroSecondCoordinate
import Definitions.hex_6c.hex_3b.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationEval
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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UnitSeriesFrobeniusLemmas
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval LMulP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {d : ℕ}
  (Y : FBChart C V O d)

theorem Formalism.L2.FormalSeriesBounds.UnitSeriesFrobeniusLemmas.hz1 : Z0 (![pt C d 1] : Fin 1 → Pt C 2 d) := by sorry
