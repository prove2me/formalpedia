-- Prove2me | Theorems.hex_89.hex_f4.Thm_P2M_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_intS_sub__996b941be806
-- name    : P2M_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_intS_sub__996b941be806
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:57:22.86417+00:00
-- url     : https://prove2.me/theorems/89f42b83-60dd-586b-a10d-c939821bf0ba
-- title:
--   P2 M Formalism L2 Formal Series Bounds Zero Point Group Law int S sub  996b941be806: P2 M Formalism L2 Formal Series Bounds Zero Point Group Law int S sub  996b941be806
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds Zero Point Group Law int S sub  996b941be806 construction uses the P2 M Formalism L2 Formal Series Bounds Zero Point Group Law int S sub  996b941be806 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L255-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L255-L261

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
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
open Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
variable (G : FGLaw C dd) {A : PS C 1 dd} {c : PS C 2 dd}

theorem P2M_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_intS_sub__996b941be806 {σ : Type} {f g : MvPowerSeries σ C} (hf : IntS V f) (hg : IntS V g) : IntS V (f - g) := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«ZeroPointGroupLaw».«intS_sub'» := P2M_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_intS_sub__996b941be806
