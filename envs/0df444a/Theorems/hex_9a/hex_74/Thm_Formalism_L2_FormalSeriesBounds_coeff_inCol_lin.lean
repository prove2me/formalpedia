-- Prove2me | Theorems.hex_9a.hex_74.Thm_Formalism_L2_FormalSeriesBounds_coeff_inCol_lin
-- name    : Formalism.L2.FormalSeriesBounds.coeff_inCol_lin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T00:48:50.730844+00:00
-- url     : https://prove2.me/theorems/9a746add-356c-4d68-9f15-aa30552a4716
-- title:
--   Formal Series Bounds: coeff in Col lin
-- statement:
--   The Formal Series Bounds construction uses the coeff in Col lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCartSelfSt.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCartSelfSt.lean#L48-L57

import Definitions.hex_e4.hex_4f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAxesSelfSt
import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C]
variable {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.coeff_inCol_lin (col : Fin 2) (f f' : MvPowerSeries (Fin dd) C)
    (h : ∀ μ : Fin dd →₀ ℕ, μ.degree ≤ 1 → coeff μ f = coeff μ f') (μ : Fin 2 × Fin dd →₀ ℕ) (hμ : μ.degree ≤ 1) :
    coeff μ (inCol col f) = coeff μ (inCol col f') := by sorry
