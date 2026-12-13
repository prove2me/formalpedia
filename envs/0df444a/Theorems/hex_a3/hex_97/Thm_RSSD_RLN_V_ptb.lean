-- Prove2me | Theorems.hex_a3.hex_97.Thm_RSSD_RLN_V_ptb
-- name    : RSSD.RLN.V_ptb
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.490501+00:00
-- url     : https://prove2.me/theorems/a3979f55-aa69-574e-871a-0d4ff1377a4d
-- title:
--   Step RLN.V_ptb in the proof of dirichlet_unique_upper
-- statement:
--   pointwise bounds for `V` on a horizontal line through the band
--
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `V_ptb (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 H : ℝ) (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (ha : hi < H) : ∃ CK, 0 ≤ CK ∧ ∀ (c : ℝ → ℂ), AEStronglyMeasurable c volume → ∀ Mc, (∀ s, ‖c s‖ ≤ Mc) → ∀ x : R2, x 1 = H → ‖V k c0 f c x‖ ≤ CK * ∫ s, RLG.kp (x 0 - s) * ‖c s‖ ∧ ∀ e : R2, ‖fderiv ℝ (V k c0 f c) x e‖ ≤ CK * ‖e‖ * ∫ s, RLG.kp (x 0 - s) * ‖c s‖ `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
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

attribute [local instance] instNACG_CLM2n3



theorem V_ptb (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 H : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (ha : hi < H) :
    ∃ CK, 0 ≤ CK ∧ ∀ (c : ℝ → ℂ), AEStronglyMeasurable c volume → ∀ Mc, (∀ s, ‖c s‖ ≤ Mc) →
      ∀ x : R2, x 1 = H →
      ‖V k c0 f c x‖ ≤ CK * ∫ s, RLG.kp (x 0 - s) * ‖c s‖ ∧
      ∀ e : R2, ‖fderiv ℝ (V k c0 f c) x e‖ ≤ CK * ‖e‖ * ∫ s, RLG.kp (x 0 - s) * ‖c s‖ := by sorry







end RLN

end













end RSSD
