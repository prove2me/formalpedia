-- Prove2me | Theorems.hex_b8.hex_55.Thm_GlobalTheory_NL_Twist_tri
-- name    : GlobalTheory.NL.Twist.tri
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:31:21.195093+00:00
-- url     : https://prove2.me/theorems/b855c563-215a-5896-96d2-e7035cc3b113
-- title:
--   Twist: tri
-- statement:
--   The Twist construction uses the tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowerSeriesTwistedScalingTriangularLaurent.lean#L29-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowerSeriesTwistedScalingTriangularLaurent.lean#L29-L52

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

theorem GlobalTheory.NL.Twist.tri (w : PowerSeries L) (u : L) (Sub : ℤ → Submodule L M) (hSub : Monotone Sub) (y : ℕ)
    (f : ℤ → M) (hf : ∃ m : ℤ, ∀ j < m, f j = 0) (hfS : ∀ j, f j ∈ Sub j) (k : ℤ)
    (hk : ∀ j < k, f j ∈ Sub (j - y)) :
    (∃ m : ℤ, ∀ j < m, conv w (fun m => u ^ m • f m) j = 0) ∧
    (∀ j, conv w (fun m => u ^ m • f m) j ∈ Sub j) ∧
    (∀ j < k, conv w (fun m => u ^ m • f m) j ∈ Sub (j - y)) ∧
    conv w (fun m => u ^ m • f m) k - (PowerSeries.constantCoeff w * u ^ k) • f k ∈ Sub (k - y) := by sorry
