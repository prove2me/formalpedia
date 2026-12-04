-- Prove2me | Theorems.hex_7b.hex_fd.Thm_Formalism_IndefR_Eqv_AdelDual_val_factorial_le
-- name    : Formalism.IndefR.Eqv.AdelDual.val_factorial_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:22:54.148541+00:00
-- url     : https://prove2.me/theorems/7bfd2b00-5c03-5b2c-8dab-da9a1c6797c2
-- title:
--   Adel Dual: val factorial le
-- statement:
--   The Adel Dual construction uses the val factorial le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/EqZeroOfMemFactorial.lean#L56-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/EqZeroOfMemFactorial.lean#L56-L74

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

theorem Formalism.IndefR.Eqv.AdelDual.val_factorial_le (v : HeightOneSpectrum (𝓞 F)) (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    Valued.v (((N * k).factorial : ℕ) : v.adicCompletion F) ≤ Valued.v ((N : ℕ) : v.adicCompletion F) ^ k := by sorry
