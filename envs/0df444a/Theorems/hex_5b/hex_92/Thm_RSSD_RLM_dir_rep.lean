-- Prove2me | Theorems.hex_5b.hex_92.Thm_RSSD_RLM_dir_rep
-- name    : RSSD.RLM.dir_rep
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.38947+00:00
-- url     : https://prove2.me/theorems/5b925ad7-15fe-5cd3-a485-c0d768952cbd
-- title:
--   Step RLM.dir_rep in the proof of dirichlet_unique_upper
-- statement:
--   **P7**: the Green flux of `w` and `G = Φ(·,x) - Φ(·,z)` through `Γ_H` equals minus the
--   boundary integral over `Γ`, assuming (B1) that `w`, `∇w` are bounded below `Γ_H`.
--
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `dir_rep (x z : R2) (H : ℝ) (hHf : fsup f < H) (hhH : h ≤ H) (hHx : H < x 1) (δ : ℝ) (hδ : 0 < δ) (hzf : ∀ s, z 1 + δ ≤ f s) (h0 : z 0 = x 0) (hband : ∃ Cb : ℝ, ∀ y ∈ Dplus f, y 1 ≤ H → ‖w y‖ ≤ Cb ∧ ‖fderiv ℝ w y‖ ≤ Cb) : ∫ t, GF w (fun y => Phi k y x - Phi k y z) (pt 0 1) (pt t H) = -∫ s, (Phi k (gpt f s) x - Phi k (gpt f s) z) * (((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
-- source:
--   Internal decomposition of the proof of dirichlet_unique_upper (after Chandler-Wilde and Zhang, SIAM J. Appl. Math. 58 (1998)).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Definitions.hex_6d.hex_71.Def_RSSD_core

namespace RSSD



















section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM



section P7
variable (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h)
  (Dw : R2 → (R2 →L[ℝ] ℂ)) (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
  (hH : IsHelmholtzOn (Dplus f) k w) (hw : ∀ s, w (gpt f s) = 0)
include hf hk hh hc hb hH hw


theorem dir_rep (x z : R2) (H : ℝ) (hHf : fsup f < H) (hhH : h ≤ H) (hHx : H < x 1) (δ : ℝ)
    (hδ : 0 < δ) (hzf : ∀ s, z 1 + δ ≤ f s) (h0 : z 0 = x 0)
    (hband : ∃ Cb : ℝ, ∀ y ∈ Dplus f, y 1 ≤ H → ‖w y‖ ≤ Cb ∧ ‖fderiv ℝ w y‖ ≤ Cb) :
    ∫ t, GF w (fun y => Phi k y x - Phi k y z) (pt 0 1) (pt t H) =
      -∫ s, (Phi k (gpt f s) x - Phi k (gpt f s) z) *
        (((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) := by sorry


end P7

end RLM

end
























end RSSD
