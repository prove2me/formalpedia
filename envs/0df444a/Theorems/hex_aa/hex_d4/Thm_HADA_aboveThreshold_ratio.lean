-- Prove2me | Theorems.hex_aa.hex_d4.Thm_HADA_aboveThreshold_ratio
-- name    : HADA.aboveThreshold_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:53:04.856143+00:00
-- url     : https://prove2.me/theorems/aad4dfd7-f30f-5f6f-bf36-d3dab99e696b
-- title:
--   Privacy of one AboveThreshold phase (discrete noise)
-- statement:
--   Let $\sigma\ge1$, $\gamma>0$, $D\in\mathbb N$. A phase has the threshold noise $Z=\eta_0$ and, for each test position $i$ in a finite set $P\not\ni0$, the test noise $\eta_i$; the test at $i$ with value $x_i$ triggers iff $\gamma Z\le x_i+\gamma\eta_i$. Fix outcomes $o_i$ that are all "no trigger" except possibly at one position $\ell$. If two value vectors satisfy $|x_i-x'_i|\le D\gamma$ for all $i\in P$, then
--   $$\nu\{\eta:\text{outcomes under }x\text{ are }o\}\le e^{3D/\sigma}\,\nu\{\eta:\text{outcomes under }x'\text{ are }o\}.$$
--   This is the privacy of AboveThreshold: shifting $Z$ by $D$ and the triggering test noise by $2D$ maps the first event into the second.
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Lemma 2.6 (privacy of AboveThreshold), p.13; the phases of Section 3.3, p.23

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- **AboveThreshold privacy (one phase).** Coordinate `0` is the threshold noise `Z`; the
coordinates in `P` carry the test noises. A test at `i` triggers iff `γ Z ≤ x i + γ η i`. If all
tests except possibly the one at `ℓ` fail (`o = false`), and the values move by at most `D γ`, the
probability of the outcome pattern changes by at most the factor `e^{3D/σ}`. -/
theorem aboveThreshold_ratio (M : ℕ) (σ γ : ℝ) (hσ : 1 ≤ σ) (hγ : 0 < γ) (D : ℕ)
    (P : Finset (Fin (M + 1))) (h0 : (0 : Fin (M + 1)) ∉ P)
    (x x' : Fin (M + 1) → ℝ) (hx : ∀ i ∈ P, |x i - x' i| ≤ D * γ)
    (o : Fin (M + 1) → Bool) (ℓ : Fin (M + 1)) (ho : ∀ i ∈ P, i ≠ ℓ → o i = false) :
    vecMeas (M + 1) σ {η | ∀ i ∈ P, (γ * (η 0 : ℝ) ≤ x i + γ * (η i : ℝ) ↔ o i = true)} ≤
      ENNReal.ofReal (Real.exp (3 * D / σ)) *
        vecMeas (M + 1) σ {η | ∀ i ∈ P, (γ * (η 0 : ℝ) ≤ x' i + γ * (η i : ℝ) ↔ o i = true)} := by sorry

end HADA
