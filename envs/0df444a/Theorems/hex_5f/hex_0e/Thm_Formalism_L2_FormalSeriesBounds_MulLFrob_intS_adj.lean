-- Prove2me | Theorems.hex_5f.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_intS_adj
-- name    : Formalism.L2.FormalSeriesBounds.MulLFrob.intS_adj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:06.367791+00:00
-- url     : https://prove2.me/theorems/5f0efe7e-f441-5d6d-b273-8ebc3b807f8a
-- title:
--   Mul LFrob: int S adj
-- statement:
--   The Mul LFrob construction uses the int S adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/GermEvalOneStandardPointSelf.lean#L185-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/GermEvalOneStandardPointSelf.lean#L185-L194

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.MulLFrob
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.MulLFrob.intS_adj {V : VF C} {σ : Type} (M : Matrix (Fin dd) (Fin dd) (MvPowerSeries σ C))
    (hM : ∀ k i, IntS V (M k i)) (k i : Fin dd) : IntS V (M.adjugate k i) := by sorry
