-- Prove2me | Theorems.hex_81.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqDer_pderiv_upG_ne
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePCEqDer.pderiv_upG_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:14:58.600487+00:00
-- url     : https://prove2.me/theorems/81e72c21-a895-5d4e-874b-0e20158711fe
-- title:
--   Row Tie PCEq Der: pderiv up G ne
-- statement:
--   The Row Tie PCEq Der construction uses the pderiv up G ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqDer.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqDer.lean#L56-L63

import Definitions.hex_2d.hex_97.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqSum2
import Definitions.hex_6f.hex_30.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqDer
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
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C]
open Formalism.L2.FormalSeriesBounds.RowTiePCEqDer
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)]

theorem Formalism.L2.FormalSeriesBounds.RowTiePCEqDer.pderiv_upG_ne (g g' : Fin 2) (h : g' ≠ g) (k : I g) (F : MvPowerSeries (I g') C) :
    MvPowerSeries.pderiv C (⟨g, k⟩ : WV I) (upG g' F) = 0 := by sorry
