-- Prove2me | Theorems.hex_9c.hex_9c.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_p0
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.z0_p0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:53:32.446276+00:00
-- url     : https://prove2.me/theorems/9c9c3d82-a277-44eb-aff4-100d05c43782
-- title:
--   Partial Deriv Eval: z0 p0
-- statement:
--   The Partial Deriv Eval construction uses the z0 p0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L187-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L187-L191

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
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
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.z0_p0 {n : ℕ} (P : Pt C n dd) (hP : ∀ j, constantCoeff (P j) = 0) :
    Z0 (![P, 0] : Fin 2 → Pt C n dd) := by sorry
