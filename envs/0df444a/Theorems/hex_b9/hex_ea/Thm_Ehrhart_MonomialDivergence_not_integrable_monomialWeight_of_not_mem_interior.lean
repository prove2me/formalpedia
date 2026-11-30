-- Prove2me | Theorems.hex_b9.hex_ea.Thm_Ehrhart_MonomialDivergence_not_integrable_monomialWeight_of_not_mem_interior
-- name    : Ehrhart.MonomialDivergence.not_integrable_monomialWeight_of_not_mem_interior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:44.97552+00:00
-- url     : https://prove2.me/theorems/b9ea03e3-2948-4b49-a5fa-f559eab350e0
-- title:
--   Ehrhart.MonomialDivergence.not_integrable_monomialWeight_of_not_mem_interior
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | EhrhartVolumeInequality | external Lean 4.33.1 validation; bundle SHA256 7150ea60aef8441515028279454832b05d0f964f3966505d147b2c1d8afe9763

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.MonomialDivergence
open Set MeasureTheory
open scoped BigOperators ENNReal

theorem Ehrhart.MonomialDivergence.not_integrable_monomialWeight_of_not_mem_interior {n : ℕ}
    {K : Set (Space n)} (hcompact : IsCompact K)
    (hconvex : Convex ℝ K)
    (hinterior : (interior K).Nonempty)
    {u : Space n} (hu : u ∉ interior K)
    {φ : Space n → ℝ} {C : ℝ}
    (hupper : ∀ x : Space n,
      φ x ≤ SupportFunction.supportFunction K x + C)
    {k : ℝ} (hk : 0 < k) :
    ¬ Integrable (MonomialIntegrability.monomialWeight k u φ)
      (volume : Measure (Space n)) := by sorry
