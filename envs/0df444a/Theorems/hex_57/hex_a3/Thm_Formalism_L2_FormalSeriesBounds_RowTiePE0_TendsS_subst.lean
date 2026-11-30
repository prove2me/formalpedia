-- Prove2me | Theorems.hex_57.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_subst
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePE0.TendsS.subst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:17:31.084872+00:00
-- url     : https://prove2.me/theorems/57a3368e-7e30-4b72-a4d9-fe22bb564e4e
-- title:
--   Tends S: subst
-- statement:
--   The Tends S construction uses the subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean#L343-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean#L343-L355

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePE0
variable {C : Type} [Field C] {V : VF C} {σ : Type}

theorem Formalism.L2.FormalSeriesBounds.RowTiePE0.TendsS.subst [Finite σ] {τ : Type} {a : ℕ → σ → MvPowerSeries τ C} {A : σ → MvPowerSeries τ C}
    {f : ℕ → MvPowerSeries σ C} {F : MvPowerSeries σ C}
    (ha0 : ∀ n s, constantCoeff (a n s) = 0) (hA0 : ∀ s, constantCoeff (A s) = 0)
    (ha : ∀ s, TendsS V (fun n => a n s) (A s)) (hf : TendsS V f F) :
    TendsS V (fun n => MvPowerSeries.subst (a n) (f n)) (MvPowerSeries.subst A F) := by sorry
