-- Prove2me | Theorems.hex_b2.hex_7c.Thm_GlobalTheory_NL_Twist_conv_mem_of_forall
-- name    : GlobalTheory.NL.Twist.conv_mem_of_forall
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:18:23.808832+00:00
-- url     : https://prove2.me/theorems/b27c3d95-b32f-4882-a35e-3dc7cfaf8ace
-- title:
--   Twist: conv mem of forall
-- statement:
--   The Twist construction uses the conv mem of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowerSeriesTwistedScalingTriangularLaurent.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowerSeriesTwistedScalingTriangularLaurent.lean#L10-L14

import Mathlib
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_76.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesTwistedScalingTriangularLaurent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.Twist
variable {L M : Type} [Field L] [TopologicalSpace L] [AddCommGroup M] [Module L M]

theorem GlobalTheory.NL.Twist.conv_mem_of_forall (w : PowerSeries L) (g : ℤ → M) (S : Submodule L M) (j : ℤ)
    (h : ∀ i : ℕ, g (j - i) ∈ S) : conv w g j ∈ S := by sorry
