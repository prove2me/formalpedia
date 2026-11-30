-- Prove2me | Theorems.hex_92.hex_a5.Thm_Formalism_IndefR_Heis_HeisG_mul_def
-- name    : Formalism.IndefR.Heis.HeisG.mul_def
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:41.698336+00:00
-- url     : https://prove2.me/theorems/92a5109c-eba5-5c67-8654-e01bb7cc30e1
-- title:
--   Heis G: mul def
-- statement:
--   The Heis G construction uses the mul def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsWeilDatum.lean#L34-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsWeilDatum.lean#L34-L34

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_9b.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_IsWeilDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open Formalism Formalism.IndefR Formalism.IndefR.Heis
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
open Formalism.IndefR.Heis.HeisG
variable {B : M →ₗ[R] M →ₗ[R] R} [Invertible (2 : R)]

theorem Formalism.IndefR.Heis.HeisG.mul_def (x y : HeisG B) : x * y = ⟨x.w + y.w, x.t + y.t + ⅟2 * B x.w y.w⟩ := by sorry
