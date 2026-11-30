-- Prove2me | Theorems.hex_d5.hex_b6.Thm_Formalism_L2_FormalSeriesBounds_coeff_rename_zero
-- name    : Formalism.L2.FormalSeriesBounds.coeff_rename_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:14:54.900052+00:00
-- url     : https://prove2.me/theorems/d5b6933d-d3c6-5312-8a30-fdd024ad850a
-- title:
--   Formal Series Bounds: coeff rename zero
-- statement:
--   The Formal Series Bounds construction uses the coeff rename zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePAddCvSelf.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePAddCvSelf.lean#L15-L27

import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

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

theorem Formalism.L2.FormalSeriesBounds.coeff_rename_zero {σ τ : Type} [Finite σ] (φ : σ → τ) (F : MvPowerSeries σ C) (e : τ →₀ ℕ) (s : τ)
    (hs : e s ≠ 0) (hsr : ∀ a, φ a ≠ s) :
    coeff e (subst (fun a => (X (φ a) : MvPowerSeries τ C)) F) = 0 := by sorry
