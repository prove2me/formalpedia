-- Prove2me | Theorems.hex_8b.hex_d9.Thm_RSSD_RLU_uprc_raise
-- name    : RSSD.RLU.uprc_raise
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.365456+00:00
-- url     : https://prove2.me/theorems/8bd9cf9a-a397-5278-ac3a-628e5fea12fd
-- title:
--   Step RLU.uprc_raise in the proof of dirichlet_unique_upper
-- statement:
--   raising the height of the UPRC representation: (iii) ⇒ (iv) of Lemma 2.4
--
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `uprc_raise (k : ℝ) (hk : 0 < k) (h0 : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ ⊤ volume) (v : R2 → ℂ) (hrep : ∀ x ∈ Uplus h0, v x = 2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t) (h : ℝ) (hh : h0 < h) : ∀ x ∈ Uplus h, v x = 2 * ∫ s, dPhi_dy2 k x (pt s h) * v (pt s h) `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
-- source:
--   Internal decomposition of the proof of dirichlet_unique_upper (after Chandler-Wilde and Zhang, SIAM J. Appl. Math. 58 (1998)).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Definitions.hex_6d.hex_71.Def_RSSD_core

namespace RSSD













section

open MeasureTheory
open MeasureTheory Filter Topology InnerProductSpace
open MeasureTheory Filter Topology InnerProductSpace Set
open MeasureTheory Metric Filter Topology
open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering
namespace RLU







































































































































set_option maxHeartbeats 1000000 in

theorem uprc_raise (k : ℝ) (hk : 0 < k) (h0 : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ ⊤ volume) (v : R2 → ℂ)
    (hrep : ∀ x ∈ Uplus h0, v x = 2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t) (h : ℝ) (hh : h0 < h) :
    ∀ x ∈ Uplus h, v x = 2 * ∫ s, dPhi_dy2 k x (pt s h) * v (pt s h) := by sorry



end RLU

end






























end RSSD
