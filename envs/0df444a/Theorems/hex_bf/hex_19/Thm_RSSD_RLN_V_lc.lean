-- Prove2me | Theorems.hex_bf.hex_19.Thm_RSSD_RLN_V_lc
-- name    : RSSD.RLN.V_lc
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.740352+00:00
-- url     : https://prove2.me/theorems/bf1970f6-c809-5e6f-af82-cf68ce4de99b
-- title:
--   Step RLN.V_lc in the proof of dirichlet_unique_upper
-- statement:
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `V_lc (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 L : ℝ) (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (hL : hi < L) (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc) : Continuous (fun t : ℝ => V k c0 f c (pt t L)) ∧ ∀ e : R2, Continuous (fun t : ℝ => fderiv ℝ (V k c0 f c) (pt t L) e) `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
-- source:
--   Internal decomposition of the proof of dirichlet_unique_upper (after Chandler-Wilde and Zhang, SIAM J. Appl. Math. 58 (1998)).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Definitions.hex_6d.hex_71.Def_RSSD_core

namespace RSSD
































section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN






lemma V_lc (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 L : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (hL : hi < L)
    (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc) :
    Continuous (fun t : ℝ => V k c0 f c (pt t L)) ∧
    ∀ e : R2, Continuous (fun t : ℝ => fderiv ℝ (V k c0 f c) (pt t L) e) := by sorry



end RLN

end











end RSSD
