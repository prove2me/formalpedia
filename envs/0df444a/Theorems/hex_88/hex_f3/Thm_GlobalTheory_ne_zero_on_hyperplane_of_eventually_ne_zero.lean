-- Prove2me | Theorems.hex_88.hex_f3.Thm_GlobalTheory_ne_zero_on_hyperplane_of_eventually_ne_zero
-- name    : GlobalTheory.ne_zero_on_hyperplane_of_eventually_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:56.162515+00:00
-- url     : https://prove2.me/theorems/88f34b21-575a-4620-92ff-43b640d0ba66
-- title:
--   Global Theory: ne zero on hyperplane of eventually ne zero
-- statement:
--   The Global Theory construction uses the ne zero on hyperplane of eventually ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/NeZeroOnHyperplaneOfEventuallyNeZero.lean#L143-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/NeZeroOnHyperplaneOfEventuallyNeZero.lean#L143-L198

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ}

theorem GlobalTheory.ne_zero_on_hyperplane_of_eventually_ne_zero {g : (ι → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g (univ.pi fun j => ball 0 (r j))) (i : ι)
    (h1 : ∃ z ∈ univ.pi fun j => ball (0 : ℂ) (r j), g (update z i 0) ≠ 0) {a : ι → ℂ}
    (ha : a ∈ univ.pi fun j => ball (0 : ℂ) (r j))
    (h0 : ∀ᶠ z in 𝓝 a, ∀ t ∈ ball (0 : ℂ) (r i), t ≠ 0 → g (update z i t) ≠ 0) :
    g (update a i 0) ≠ 0 := by sorry
