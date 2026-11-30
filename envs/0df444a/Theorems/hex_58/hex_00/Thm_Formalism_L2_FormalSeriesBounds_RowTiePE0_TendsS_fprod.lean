-- Prove2me | Theorems.hex_58.hex_00.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_fprod
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePE0.TendsS.fprod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:25:09.829109+00:00
-- url     : https://prove2.me/theorems/580051ec-fa69-4970-bc72-2e75cdcb53e6
-- title:
--   Tends S: fprod
-- statement:
--   The Tends S construction uses the fprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean#L247-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean#L247-L252

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod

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

theorem Formalism.L2.FormalSeriesBounds.RowTiePE0.TendsS.fprod {ι : Type} (d : ι →₀ ℕ) {a : ℕ → ι → MvPowerSeries σ C} {A : ι → MvPowerSeries σ C}
    (ha : ∀ i, TendsS V (fun n => a n i) (A i)) :
    TendsS V (fun n => d.prod fun i e => a n i ^ e) (d.prod fun i e => A i ^ e) := by sorry
