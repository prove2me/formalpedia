-- Prove2me | Theorems.hex_bb.hex_00.Thm_Formalism_L2_FormalSeriesBounds_LimTy_isCv_lim
-- name    : Formalism.L2.FormalSeriesBounds.LimTy.isCv_lim
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:50:19.617522+00:00
-- url     : https://prove2.me/theorems/bb005f74-f34f-4a30-831d-e104e754732d
-- title:
--   Lim Ty: is Cv lim
-- statement:
--   The Lim Ty construction uses the is Cv lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLimTy.lean#L74-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLimTy.lean#L74-L86

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_68.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimTy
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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0
open Formalism.L2.FormalSeriesBounds.LimTy
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.LimTy.isCv_lim {σ : Type} {γ : ℕ → σ → PowerSeries C} {Γ : σ → PowerSeries C}
    (h : ∀ i, TendsS V (fun k => γ k i) (Γ i)) (hc : ∀ k, IsCv V (γ k)) : IsCv V Γ := by sorry
