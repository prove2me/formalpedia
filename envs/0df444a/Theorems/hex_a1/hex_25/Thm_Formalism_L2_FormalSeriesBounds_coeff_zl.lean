-- Prove2me | Theorems.hex_a1.hex_25.Thm_Formalism_L2_FormalSeriesBounds_coeff_zl
-- name    : Formalism.L2.FormalSeriesBounds.coeff_zl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:29:26.605221+00:00
-- url     : https://prove2.me/theorems/a1253722-cb77-5066-a4be-c46b2094d315
-- title:
--   Formal Series Bounds: coeff zl
-- statement:
--   The Formal Series Bounds construction uses the coeff zl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroCompCoordinate.lean#L42-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroCompCoordinate.lean#L42-L57

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_bf.hex_a9.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroCompCoordinate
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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open SelfAdjointLinearTerm

theorem Formalism.L2.FormalSeriesBounds.coeff_zl {C : Type} [Field C] {dd : ℕ} (v : Fin dd → C) (F : PS C 2 dd) (ν : Fin 1 × Fin dd →₀ ℕ) :
    MvPowerSeries.coeff ν (zl v F) = ∑ j, v j * MvPowerSeries.coeff
      (ν.mapDomain (fun q : Fin 1 × Fin dd => ((0 : Fin 2), q.2)) + Finsupp.single ((1 : Fin 2), j) 1) F := by sorry
