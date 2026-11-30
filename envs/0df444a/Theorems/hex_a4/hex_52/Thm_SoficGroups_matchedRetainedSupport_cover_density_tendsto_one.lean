-- Prove2me | Theorems.hex_a4.hex_52.Thm_SoficGroups_matchedRetainedSupport_cover_density_tendsto_one
-- name    : SoficGroups.matchedRetainedSupport_cover_density_tendsto_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:21.023082+00:00
-- url     : https://prove2.me/theorems/a4523fef-0100-4380-b92a-354cbece25ff
-- title:
--   SoficGroups.matchedRetainedSupport_cover_density_tendsto_one
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open Filter Topology
universe u v w
open scoped Pointwise commutatorElement symmDiff

theorem SoficGroups.matchedRetainedSupport_cover_density_tendsto_one
    {V : ℕ → Type*} [∀ n, DecidableEq (V n)]
    (U : ∀ n, Finset (V n)) (hU : ∀ n, (U n).Nonempty)
    (P : ∀ n, Finpartition (U n))
    (R : ∀ n, Finset (Finset (V n)))
    (hR : ∀ n, R n ⊆ (P n).parts)
    (hdiscard : Tendsto
      (fun n => (((U n \ matchedRetainedSupport (R n)).card : ℝ) /
        (U n).card)) atTop (𝓝 0)) :
    Tendsto
      (fun n => ((matchedRetainedSupport (R n)).card : ℝ) / (U n).card)
      atTop (𝓝 1) := by sorry
