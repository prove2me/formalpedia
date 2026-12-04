-- Prove2me | Theorems.hex_7c.hex_e8.Thm_Formalism_IndefR_Eqv_AdelDual_exists_pow_lt
-- name    : Formalism.IndefR.Eqv.AdelDual.exists_pow_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:18:56.330266+00:00
-- url     : https://prove2.me/theorems/7ce8d270-caa1-51d9-a106-8cd653701f52
-- title:
--   Adel Dual: exists pow lt
-- statement:
--   The Adel Dual construction uses the exists pow lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/EqZeroOfMemFactorial.lean#L12-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/EqZeroOfMemFactorial.lean#L12-L35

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

theorem Formalism.IndefR.Eqv.AdelDual.exists_pow_lt {c a : WithZero (Multiplicative ℤ)} (ha : a ≠ 0) (hc : c < 1) : ∃ k : ℕ, c ^ k < a := by sorry
