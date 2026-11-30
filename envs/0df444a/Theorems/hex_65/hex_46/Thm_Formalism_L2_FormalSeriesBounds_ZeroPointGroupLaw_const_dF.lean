-- Prove2me | Theorems.hex_65.hex_46.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_const_dF
-- name    : Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.const_dF
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:14:52.788857+00:00
-- url     : https://prove2.me/theorems/6546f377-35a7-5d22-9590-57818e64a917
-- title:
--   Zero Point Group Law: const d F
-- statement:
--   The Zero Point Group Law construction uses the const d F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L60-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L60-L79

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv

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

theorem Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.const_dF (G : FGLaw C dd) (i j : Fin dd) :
    MvPowerSeries.constantCoeff (MvPowerSeries.pderiv C ((1 : Fin 2), j) (G.F i)) = if j = i then 1 else 0 := by sorry
