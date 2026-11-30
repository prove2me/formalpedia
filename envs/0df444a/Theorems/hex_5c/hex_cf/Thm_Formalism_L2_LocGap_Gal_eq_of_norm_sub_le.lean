-- Prove2me | Theorems.hex_5c.hex_cf.Thm_Formalism_L2_LocGap_Gal_eq_of_norm_sub_le
-- name    : Formalism.L2.LocGap.Gal.eq_of_norm_sub_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:50:30.109677+00:00
-- url     : https://prove2.me/theorems/5ccf5494-836e-4d1a-8a6a-a1c8e49ec467
-- title:
--   Gal: eq of norm sub le
-- statement:
--   The Gal construction uses the eq of norm sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/AddValuationAlgebraMapPadicIntUnitEqZero.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/AddValuationAlgebraMapPadicIntUnitEqZero.lean#L31-L35

import Mathlib
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
import Definitions.hex_c9.hex_a4.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_AddValuationAlgebraMapPadicIntUnitEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups Filter Topology
open scoped Classical
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.L2.LocGap.Gal.eq_of_norm_sub_le {x y : ℚ_[l]} (h : ∀ m : ℕ, ‖x - y‖ ≤ (l : ℝ) ^ (-(m : ℤ))) : x = y := by sorry
