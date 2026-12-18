-- Prove2me | Theorems.hex_99.hex_b5.Thm_CalibMechDesign_vanishingQuotaAdjustment
-- name    : CalibMechDesign.vanishingQuotaAdjustment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:23:35.967672+00:00
-- url     : https://prove2.me/theorems/99b51bb8-bb03-51dc-b506-d9b14da045f9
-- title:
--   The expected fraction of truthful reports adjusted by quotas vanishes
-- statement:
--   Let $D_n$ be a sequence of causal report lotteries on a finite type set. On each square block it passes the current report unchanged whenever the observed prefix fits all the block quotas. For i.i.d. truthful types $X_n$ with law $f$,
--   $$\frac1T\sum_{n<T}\mathbb E[1-D_n(X_n\mid X_0,\ldots,X_n)]\longrightarrow 0.$$
--   Thus a growing-block mechanism can impose effective-report quotas while asymptotically preserving honest reports.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.2, Proposition C.1, proof following (C.46)–(C.47), pp. 57–58. Square-block fractional quota version of the vanishing adjustment argument.

import Theorems.hex_12.hex_ca.Thm_CalibMechDesign_quotaOverflowBound
open CalibMechDesign Filter Finset Topology Classical

theorem CalibMechDesign.vanishingQuotaAdjustment {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (D : (n : ℕ) → (Fin (n+1) → Θ) → Θ → ℝ) (hD : ∀ n x, D n x ∈ stdSimplex ℝ Θ)
    (hgood : ∀ (x : ℕ → Θ) (k i : ℕ), i < 2*k+1 →
        (∀ j, (∑ l ∈ range (i+1), if x (k*k+l) = j then (1:ℝ) else 0) ≤ (2*k+1:ℕ) * f j) →
        ∀ j, D (k*k+i) (fun l => x l.val) j = if x (k*k+i) = j then 1 else 0) :
    let E (n : ℕ) := ∑ x : Fin (n+1) → Θ, (∏ l, f (x l)) * (1 - D n x (x (Fin.last n)))
    Tendsto (fun T : ℕ => (∑ n ∈ range T, E n)/T) atTop (𝓝 0) := by sorry
