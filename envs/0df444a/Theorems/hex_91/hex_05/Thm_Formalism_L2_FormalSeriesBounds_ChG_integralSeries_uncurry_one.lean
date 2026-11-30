-- Prove2me | Theorems.hex_91.hex_05.Thm_Formalism_L2_FormalSeriesBounds_ChG_integralSeries_uncurry_one
-- name    : Formalism.L2.FormalSeriesBounds.ChG.integralSeries_uncurry_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:36:25.229578+00:00
-- url     : https://prove2.me/theorems/9105e24e-b8b7-4920-84f1-4592806ac47b
-- title:
--   Ch G: integral Series uncurry one
-- statement:
--   The Ch G construction uses the integral Series uncurry one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ChartHypothesisOfCharacters.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ChartHypothesisOfCharacters.lean#L22-L24

import Definitions.hex_15.hex_1e.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffPderivUncurry
import Definitions.hex_21.hex_d3.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSingleSubstOfLowDegree
import Definitions.hex_78.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_ChartHypothesisOfCharacters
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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.FormalSeriesBounds.ChG
open VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ}
  {I : Fin 2 → Type} [∀ g, Fintype (I g)]

theorem Formalism.L2.FormalSeriesBounds.ChG.integralSeries_uncurry_one {χ : PS C 1 dd} (h : IntS V χ) : IntS V (un1 χ) := by sorry
