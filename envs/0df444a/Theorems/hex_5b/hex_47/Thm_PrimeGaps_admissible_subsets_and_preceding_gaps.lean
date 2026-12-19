-- Prove2me | Theorems.hex_5b.hex_47.Thm_PrimeGaps_admissible_subsets_and_preceding_gaps
-- name    : PrimeGaps.admissible_subsets_and_preceding_gaps
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:46:18.413654+00:00
-- url     : https://prove2.me/theorems/5b477505-5fcc-5546-8302-86d9f1ac58f8
-- title:
--   Admissible subsets and recurrent prime gaps with unbounded preceding gaps
-- statement:
--   A finite integer set is admissible if it misses a residue class for every prime modulus. Let $(q,r)$ be one of $(1,295),(2,148),(6,99)$. Let $P_-$ consist of positive gaps $d$ for which every $M\in\mathbf N$ admits consecutive primes $a<b<c$ with $b-a>M$ and $c-b=d$. Write $L(k)$ for the common-leading-coefficient sieve assertion: for any $k$ distinct integral affine forms $Qt+b+h$, $Q>0$, with no fixed prime divisor, at least two are prime for arbitrarily large integral $t$.
--   This theorem collects the following results with the analytic inputs explicitly separated.
--
--   - Extraction of an admissible dilation of 50 elements from each threshold pair.
--   - The bounds $1/294\le\delta(2,50)\le1/210$ for plausible pairs.
--   - Under $L(50)$, the difference-set and lower Banach density conclusions of Theorem 2, and intersections with the 123 even candidates up to $246a$ and the 85 multiples of $6a$ up to $510a$ for each positive $a$.
--   - Under $L(37)$, the 58-candidate bound up to $348a$.
--   - Under $L(50)$, initial-multiple progressions of every finite length inside $P_-\cap6\mathbf N$.
--   - The fixed and growing Chen-pair isolation estimates, relative to the progression bound and, for the growing margin, the primorial estimate.
--
--   The finite exhaustive minimum-diameter classification and optimality of the single-class deletion computation are outside this theorem. The analytic input $L(37)$ is a separate conditional assumption. This formalization, prepared with ChatGPT and Codex, verifies the implications; the external analytic inputs are not proved here.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=1 — Adnan Ahmad, Theorems 1–3 (gap-list part), Equation (3), Corollary 7, Proposition 8

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.admissible_subsets_and_preceding_gaps : (∀ (q r : ℕ) (s : Finset ℤ),
    PrimeGaps.Threshold q r → s.card = r → ∃ t ⊆ s, t.card = 50 ∧ PrimeGaps.Admissible (PrimeGaps.dilate q t)) ∧
  (1 / 294 ≤ PrimeGaps.delta250 ∧ PrimeGaps.delta250 ≤ 1 / 210) ∧
    (PrimeGaps.DHL 50 →
        ∀ (q r : ℕ),
          PrimeGaps.Threshold q r →
            PrimeGaps.DeltaStar r (PrimeGaps.scaled PrimeGaps.PreGap q) ∧
              (∀ (N : ℕ), N / (r - 1) ≤ (PrimeGaps.window (PrimeGaps.scaled PrimeGaps.PreGap q) 0 N).card) ∧
                1 / ↑(r - 1) ≤ PrimeGaps.lowerBanach (PrimeGaps.scaled PrimeGaps.PreGap q)) ∧
      (PrimeGaps.DHL 50 →
          ∀ (a : ℕ),
            0 < a →
              (∃ j, 1 ≤ j ∧ j ≤ 123 ∧ PrimeGaps.PreGap (2 * a * j)) ∧
                ∃ j, 1 ≤ j ∧ j ≤ 85 ∧ PrimeGaps.PreGap (6 * a * j)) ∧
        (PrimeGaps.DHL 37 → ∀ (a : ℕ), 0 < a → ∃ j, 1 ≤ j ∧ j ≤ 58 ∧ PrimeGaps.PreGap (6 * a * j)) ∧
          (PrimeGaps.DHL 50 → ∀ (k : ℕ), ∃ D, 0 < D ∧ 6 ∣ D ∧ ∀ (j : ℕ), 1 ≤ j → j ≤ k → PrimeGaps.PreGap (j * D)) ∧
            (PrimeGaps.LewulisAP → ∀ (M : ℕ), PrimeGaps.ChenLower (fun x => M) 2) ∧
              (PrimeGaps.LewulisAP →
                PrimeGaps.PrimorialPNT →
                  ∀ (c ε : ℝ), 0 < c → 0 < ε → PrimeGaps.ChenLower (PrimeGaps.margin c) (2 + c + ε)) := by sorry
