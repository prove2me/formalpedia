-- Prove2me | Theorems.hex_bd.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_mm_A_ndvd
-- name    : Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.mm_A_ndvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:14:53.427478+00:00
-- url     : https://prove2.me/theorems/bdac1924-1a1a-56cc-bb29-087d8df6c33b
-- title:
--   Zero Point Group Law: mm A ndvd
-- statement:
--   The Zero Point Group Law construction uses the mm A ndvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L229-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L229-L253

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

theorem Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.mm_A_ndvd (hF : ∀ i, IntS V (G.F i)) (hA : IntS V A) (hc : IntS V c)
    (hlin : ∀ j : Fin dd, V.MM (MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), j) 1) A))
    (hfe : ∀ μ, V.MM (MvPowerSeries.coeff μ (cobd G.F A - frobTw V.l c)))
    (μ : Fin 1 × Fin dd →₀ ℕ) (hμ : ¬ ∀ s, V.l ∣ μ s) : V.MM (MvPowerSeries.coeff μ A) := by sorry
