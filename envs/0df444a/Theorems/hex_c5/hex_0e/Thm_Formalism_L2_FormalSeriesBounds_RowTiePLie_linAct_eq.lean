-- Prove2me | Theorems.hex_c5.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLie_linAct_eq
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePLie.linAct_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:14:30.586802+00:00
-- url     : https://prove2.me/theorems/c50e191e-21a1-5273-822e-f0d79cfd7d86
-- title:
--   Row Tie PLie: lin Act eq
-- statement:
--   The Row Tie PLie construction uses the lin Act eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePProjLie.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePProjLie.lean#L21-L23

import Definitions.hex_fa.hex_6e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFBTop
import Definitions.hex_37.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePSplitDef
import Definitions.hex_9a.hex_33.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjLie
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
open Formalism.L2.FormalSeriesBounds.RowTiePLie
open PartialDerivEval RowTiePE0 RowTiePProj RowTiePLSmall RowTiePSplit
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.RowTiePLie.linAct_eq (φ : Pt C 1 dd) (v : Fin dd → C) : linAct φ v = Matrix.mulVec (linM φ) v := by sorry
