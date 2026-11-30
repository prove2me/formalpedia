-- Prove2me | Theorems.hex_5e.hex_a0.Thm_holM_mem_unitary
-- name    : holM_mem_unitary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:24:31.136666+00:00
-- url     : https://prove2.me/theorems/5ea09ed3-8c71-568b-be7e-75b4c0ecffcf
-- title:
--   hol M mem unitary: hol M mem unitary
-- statement:
--   The hol M mem unitary construction uses the hol M mem unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1244-L1247
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1244-L1247

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem holM_mem_unitary (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    holH G k r * star (holR G k r) ∈ unitary (L2N →L[ℂ] L2N) := by sorry
