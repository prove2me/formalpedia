-- Prove2me | Theorems.hex_57.hex_8e.Thm_Formalism_L2_FormalSeriesBounds_LogEx_pderiv_swap
-- name    : Formalism.L2.FormalSeriesBounds.LogEx.pderiv_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:38:25.753644+00:00
-- url     : https://prove2.me/theorems/578e2b5b-5c65-5063-9f2d-c07c167f05cb
-- title:
--   Log Ex: pderiv swap
-- statement:
--   The Log Ex construction uses the pderiv swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L145-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L145-L156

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

theorem Formalism.L2.FormalSeriesBounds.LogEx.pderiv_swap (j l : Fin d) :
    ev (n := 2) ![pt C d 1, pt C d 0] (pderiv C ((1 : Fin 2), l) (G.F j)) = pderiv C ((0 : Fin 2), l) (G.F j) := by sorry
