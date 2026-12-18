-- Prove2me | Theorems.hex_d3.hex_60.Thm_ChaosAutobid_lemma_3_2
-- name    : ChaosAutobid.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:29.639062+00:00
-- url     : https://prove2.me/theorems/d360a10c-f3ff-5105-a82d-880d545dc585
-- title:
--   Lemma 3.2 (corrected: h absolutely continuous) — a single autobidder whose utility is any decreasing absolutely continuous h up to a constant
-- statement:
--   **Lemma 3.2** (corrected). Let $h : [1.1, 1.9] \to \mathbb R$ be absolutely continuous, differentiable almost everywhere with $h'(m) < 0$ for almost every $m$. There is an autobidding system with a single autobidder (finite items with reserve prices and finitely many reserve-price continua) and a constant $c$ such that the autobidder's utility is $u(m) = h(m) + c$ for every multiplier $m \in [1.1, 1.9]$.
--
--   Differences from the source:
--   - correction: h : [1.1, 1.9] → ℝ continuous and differentiable almost everywhere with h′ < 0 → h absolutely continuous on [1.1, 1.9] (`AbsolutelyContinuousOnInterval h 1.1 1.9`, which implies continuity), differentiable almost everywhere with h′ < 0 almost everywhere; reason: false as printed: with C the Cantor function, h(x) = −x + 2C((x − 1.1)/0.8) is continuous with h′ = −1 a.e., but h(1.9) − h(1.1) = 1.2 > 0, while the utility of every instance is nonincreasing in the multiplier above 1 (every item won at multiplier m > 1 is paid more than its value; a continuum adds (1 − p)ρ(p) ≤ 0 for p ≥ 1); the proof's density ρ = h′/(1 − p) and ∫ h′ = h(m) − h(1.1) need absolute continuity. Excluded cases: continuous a.e.-differentiable h that are not absolutely continuous; for each of them the conclusion fails, since a continuous utility of a system is absolutely continuous (finitely many jumps from finite items, an integral of a density otherwise)
--   - encoding: an instance with a single autobidder; h defined on [1.1, 1.9] → a `System 1` (finite items with reserves and finitely many continua); h : ℝ → ℝ of which only the values on [1.1, 1.9] are used; reason: Lean convention; the paper's construction is a single continuum, which is such a system
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, Lemma 3.2, p. 10 (PDF 12); proof p. 36 (PDF 38)

import Mathlib
import Definitions.hex_0f.hex_52.Def_ChaosAutobid_Model

namespace ChaosAutobid

open MeasureTheory

/-- **Lemma 3.2** (corrected) (arXiv:2602.09118v1, p. 10, PDF 12; proof p. 36, PDF 38): let
`h : [1.1, 1.9] → ℝ` be absolutely continuous, differentiable almost everywhere with `h' < 0`
almost everywhere. There is an instance (a single autobidder) whose utility equals `h` modulo an
additive constant: `u(m) = h(m) + c` for every multiplier `m ∈ [1.1, 1.9]`.

**Formalization Note** The page assumes only "continuous and differentiable almost everywhere with
`h' < 0`", under which the lemma is false (Cantor-type counterexample); absolute continuity is the
added premise. Only the values of `h` on `[1.1, 1.9]` matter. -/
theorem lemma_3_2 (h : ℝ → ℝ) (hac : AbsolutelyContinuousOnInterval h 1.1 1.9)
    (hderiv : ∀ᵐ x ∂(volume.restrict (Set.Icc (1.1 : ℝ) 1.9)),
      DifferentiableAt ℝ h x ∧ deriv h x < 0) :
    ∃ (S : System 1) (c : ℝ), ∀ m ∈ Set.Icc (1.1 : ℝ) 1.9,
      S.utility (fun _ => m) 0 = h m + c := by sorry

end ChaosAutobid
