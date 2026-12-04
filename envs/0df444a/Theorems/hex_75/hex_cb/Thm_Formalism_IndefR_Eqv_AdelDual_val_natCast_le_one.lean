-- Prove2me | Theorems.hex_75.hex_cb.Thm_Formalism_IndefR_Eqv_AdelDual_val_natCast_le_one
-- name    : Formalism.IndefR.Eqv.AdelDual.val_natCast_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:17:56.590895+00:00
-- url     : https://prove2.me/theorems/75cbeabe-2979-5d23-99f4-3b0f44ab5f31
-- title:
--   Adel Dual: val nat Cast le one
-- statement:
--   The Adel Dual construction uses the val nat Cast le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/EqZeroOfMemFactorial.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/EqZeroOfMemFactorial.lean#L39-L42

import Mathlib
import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_89.hex_6c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EqZeroOfMemFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.AdelDual
open Filter Topology
open IsDedekindDomain NumberField
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.IndefR.Eqv.AdelDual.val_natCast_le_one (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : Valued.v (n : v.adicCompletion F) ≤ 1 := by sorry
