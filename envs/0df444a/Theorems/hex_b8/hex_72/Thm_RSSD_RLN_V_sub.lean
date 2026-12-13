-- Prove2me | Theorems.hex_b8.hex_72.Thm_RSSD_RLN_V_sub
-- name    : RSSD.RLN.V_sub
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.413361+00:00
-- url     : https://prove2.me/theorems/b8727737-e343-541a-923b-ce83411880e1
-- title:
--   Step RLN.V_sub in the proof of dirichlet_unique_upper
-- statement:
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `V_sub (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 : ℝ) (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (c1 c2 : ℝ → ℂ) (h1 : AEStronglyMeasurable c1 volume) (h2 : AEStronglyMeasurable c2 volume) (M1 M2 : ℝ) (hM1 : ∀ s, ‖c1 s‖ ≤ M1) (hM2 : ∀ s, ‖c2 s‖ ≤ M2) (x : R2) (hx : hi < x 1) : V k c0 f c1 x - V k c0 f c2 x = V k c0 f (c1 - c2) x `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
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





lemma V_sub (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo)
    (c1 c2 : ℝ → ℂ) (h1 : AEStronglyMeasurable c1 volume) (h2 : AEStronglyMeasurable c2 volume)
    (M1 M2 : ℝ) (hM1 : ∀ s, ‖c1 s‖ ≤ M1) (hM2 : ∀ s, ‖c2 s‖ ≤ M2) (x : R2) (hx : hi < x 1) :
    V k c0 f c1 x - V k c0 f c2 x = V k c0 f (c1 - c2) x := by sorry




end RLN

end











end RSSD
