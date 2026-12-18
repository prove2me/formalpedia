-- Prove2me | Theorems.hex_54.hex_93.Thm_ChaosAutobid_lemma_4_7
-- name    : ChaosAutobid.lemma_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:09.145722+00:00
-- url     : https://prove2.me/theorems/54939992-2ab8-53de-9e43-24ed72ec7100
-- title:
--   Lemma 4.7 — a single autobidder whose utility is any unimodal h with h(0) = 0 and h''(1) existing
-- statement:
--   **Lemma 4.7.** Let $h : [0, \infty) \to \mathbb R$ be differentiable, nondecreasing on $[0, 1)$ and nonincreasing on $(1, \infty)$, with $h(0) = 0$ and such that $h''(1)$ exists. There is an autobidding system with a single autobidder whose utility is $u(m) = h(m)$ for every multiplier $m \ge 0$.
--
--   Differences from the source:
--   - generalization: h increasing in [0, 1) and decreasing in (1, ∞) → h nondecreasing (`MonotoneOn`) on [0, 1) and nonincreasing (`AntitoneOn`) on (1, ∞); reason: the non-strict reading of the words; strictly monotone h are a special case, so the statement specializes to the strict reading
--   - encoding: h : [0, ∞) → ℝ differentiable; h″(1) exists; 'an instance' → h : ℝ → ℝ, `DifferentiableOn ℝ h (Set.Ici 0)` (one-sided at 0); `DifferentiableAt ℝ (deriv h) 1`; a `System 1`; reason: Lean conventions; only values on [0, ∞) are used; the paper's instance is a single continuum, which is such a system
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, Lemma 4.7, p. 20 (PDF 22)

import Mathlib
import Definitions.hex_0f.hex_52.Def_ChaosAutobid_Model

namespace ChaosAutobid

/-- **Lemma 4.7** (arXiv:2602.09118v1, p. 20, PDF 22): let `h : [0, ∞) → ℝ` be differentiable,
increasing (nondecreasing) on `[0, 1)` and decreasing (nonincreasing) on `(1, ∞)`, with `h(0) = 0`
and such that `h''(1)` exists. There is an instance (a single autobidder) whose utility equals `h`:
`u(m) = h(m)` for every multiplier `m ≥ 0`.

**Formalization Note** "Increasing"/"decreasing" are read as monotone (`MonotoneOn`/`AntitoneOn`).
Differentiability on `[0, ∞)` is one-sided at `0`; `h''(1)` exists means `h'` is differentiable at
`1`. -/
theorem lemma_4_7 (h : ℝ → ℝ) (hd : DifferentiableOn ℝ h (Set.Ici 0))
    (hinc : MonotoneOn h (Set.Ico 0 1)) (hdec : AntitoneOn h (Set.Ioi 1)) (h0 : h 0 = 0)
    (h2 : DifferentiableAt ℝ (deriv h) 1) :
    ∃ S : System 1, ∀ m : ℝ, 0 ≤ m → S.utility (fun _ => m) 0 = h m := by sorry

end ChaosAutobid
