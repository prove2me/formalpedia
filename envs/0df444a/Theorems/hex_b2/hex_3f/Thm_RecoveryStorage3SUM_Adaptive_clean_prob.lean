-- Prove2me | Theorems.hex_b2.hex_3f.Thm_RecoveryStorage3SUM_Adaptive_clean_prob
-- name    : RecoveryStorage3SUM.Adaptive.clean_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:05:08.731259+00:00
-- url     : https://prove2.me/theorems/b23f4249-c79e-4300-b139-8b312633f76c
-- title:
--   A fresh run is clean for a fixed target with probability $1-O(1/\log^2 n)$
-- statement:
--   Fix $0\le\delta<1$ and polynomial bounds $H,\kappa$. There are $C>0$ and $n_0$ such that for $n\ge n_0$, sets $A,B$ of $n$ integers bounded by $H(n+2)^\kappa$, a target $c$ with the same bound, and a sample $R$ of the prescribed size, a uniform prime $p\in[\lceil n^{2-\delta}\log^3n\rceil,2\lceil n^{2-\delta}\log^3n\rceil)$ satisfies
--
--   $$\Pr_p\bigl[\exists c'\in C^\star:\ c'\neq c,\ c'\equiv_p c\bigr]\le\frac{C}{\log^2 n},$$
--
--   where $C^\star=R+B$ is the marked set. This is the single-run estimate in the proof of Lemma 4.4 (p.11).
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §4.1, proof of Lemma 4.4, p.11

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws

set_option autoImplicit false

namespace RecoveryStorage3SUM.Adaptive

theorem clean_prob (H κ : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ (A B R : Finset ℤ) (c : ℤ), n₀ ≤ A.card → B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      PolyBounded H κ A.card c → R ∈ sampleSpace A δ →
      unifProb (primeSpace A.card δ) (fun p => ¬ CleanFor B R p c) ≤
        C / Real.log A.card ^ 2 := by sorry

end RecoveryStorage3SUM.Adaptive
