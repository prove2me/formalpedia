-- Prove2me | Theorems.hex_7b.hex_e4.Thm_Formalism_L2_FormalSeriesBounds_CocycleSliceMultiplication_z2
-- name    : Formalism.L2.FormalSeriesBounds.CocycleSliceMultiplication.z2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:30:34.939036+00:00
-- url     : https://prove2.me/theorems/7be4b132-8bbf-5cd3-a9f6-222edfa05c40
-- title:
--   Cocycle Slice Multiplication: z2
-- statement:
--   The Cocycle Slice Multiplication construction uses the z2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSliceMultiplication.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSliceMultiplication.lean#L31-L33

import Definitions.hex_7a.hex_e8.Def_Formalism_LocalToGlobal_CharacterGerms_RaiseSecondFirstEqZero
import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_9a.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSliceMultiplication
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.CocycleSliceMultiplication
open PartialDerivEval CocycleIdentity CocycleCoordinateParts
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.CocycleSliceMultiplication.z2 : Z0 (![pt C dd 2] : Fin 1 → Pt C 3 dd) := by sorry
