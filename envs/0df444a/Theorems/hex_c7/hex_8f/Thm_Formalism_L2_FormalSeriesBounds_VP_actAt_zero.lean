-- Prove2me | Theorems.hex_c7.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_VP_actAt_zero
-- name    : Formalism.L2.FormalSeriesBounds.VP.actAt_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T10:25:36.546513+00:00
-- url     : https://prove2.me/theorems/c78ff3f1-aedf-5b70-b3bf-fff3fe9744a7
-- title:
--   VP: act At zero
-- statement:
--   The VP construction uses the act At zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoordinateChangeComp1IntertwinesAction.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoordinateChangeComp1IntertwinesAction.lean#L67-L70

import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Definitions.hex_05.hex_f6.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinateChangeComp1IntertwinesAction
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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ : Type}
variable (Y : FBChart C V O dd)

theorem Formalism.L2.FormalSeriesBounds.VP.actAt_zero (x : O) : actAt Y x (fun _ : Fin dd => (0 : MvPowerSeries τ C)) = fun _ => 0 := by sorry
