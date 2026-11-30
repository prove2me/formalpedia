-- Prove2me | Theorems.hex_c4.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_LogEx_eval_eval_single
-- name    : Formalism.L2.FormalSeriesBounds.LogEx.eval_eval_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:24:50.236889+00:00
-- url     : https://prove2.me/theorems/c44a4d4f-893f-54d2-85b0-a3d1c29f6e70
-- title:
--   Log Ex: eval eval single
-- statement:
--   The Log Ex construction uses the eval eval single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L57-L63

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LogEx
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {d : ℕ} (G : FGLaw C d)

theorem Formalism.L2.FormalSeriesBounds.LogEx.eval_eval_single {m n : ℕ} {a : Pt C m d} (ha0 : Z0 (![a] : Fin 1 → Pt C m d)) {E : Fin m → Pt C n d} (hE : Z0 E)
    {a' : Pt C n d} (ha : ∀ i, ev E (a i) = a' i) (f : PS C 1 d) : ev E (ev ![a] f) = ev ![a'] f := by sorry
