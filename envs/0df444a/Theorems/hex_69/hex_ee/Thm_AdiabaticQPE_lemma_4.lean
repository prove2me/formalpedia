-- Prove2me | Theorems.hex_69.hex_ee.Thm_AdiabaticQPE_lemma_4
-- name    : AdiabaticQPE.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:43.583483+00:00
-- url     : https://prove2.me/theorems/69eebfa2-6bca-5600-85ad-189620a8ac47
-- title:
--   Lemma 4 — uniform derivative bounds and endpoint flatness of the normalized comparator
-- statement:
--   Fix $q>1$ and a Denjoy–Carleman clock $F$. There are constants $C,R>0$, depending only on $q$ and $F$, such that for every $\nu\in(0,1/2]$, every detuning $\Delta$ with $d=|\Delta|\in[\nu,1]$ (either sign of $\Delta$) and every $n\ge1$, the normalized comparator $K_\Delta(z)$ on $[0,Z_\Delta]$ is smooth and
--   $$
--   \|K_\Delta^{(n)}\|_\infty\le CR^nM_n,\qquad\|K_\Delta^{(n)}\|_1\le CR^nM_n\qquad(58),
--   $$
--   where derivatives and the $L^1$ norm are taken with respect to $z$, and
--   $$
--   K_\Delta^{(n)}(0)=K_\Delta^{(n)}(Z_\Delta)=0,\qquad n\ge1\qquad(59),
--   $$
--   $Z_\Delta$ the final value of $z$.
--
--   The lemma verifies the hypotheses (33)–(34) of Theorem 3 for the normalized comparator, uniformly in the resolution $\nu$ and the detuning; in particular the long interval $[0,Z_\Delta]$ does not enter the constants.
--
--   **Formalization Note** $K_\Delta$ is the function of $z$ from the definition `normComparator`; it does not depend on $A$. Derivatives are entrywise and within $[0,Z_\Delta]$.
--
--   Differences from the source:
--   - generalization: the fixed Denjoy–Carleman clock $F_q$ → every clock $F$ satisfying `IsDCClock q F` (smooth and monotone on $[0,1]$, $F=0$ near $0$, $F=1$ near $1$, bounds (14)), with the constants chosen after $F$; reason: the paper's constants may depend on the fixed clock (p. 7); Lemma 2 supplies such a clock, so the statement specializes to the paper's
--   - reading: (58) for the derivatives of $K_\Delta$ → smoothness of $K_\Delta$ on $[0,Z_\Delta]$ stated as a conclusion together with (58)–(59); reason: (58) presupposes that the derivatives exist; stating it prevents a vacuous reading of the bounds
--   - encoding: resolved $d\in[\nu,1]$, $\sigma=\mathrm{sgn}\,\Delta\in\{\pm1\}$ → every real $\Delta$ with $\nu\le|\Delta|\le1$; reason: the pairs $(d,\sigma)$ are exactly the $\Delta$ with $|\Delta|=d$
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Lemma 4, p. 13

import Mathlib
import Definitions.hex_a3.hex_a8.Def_AdiabaticQPE_Clock
import Definitions.hex_50.hex_1c.Def_AdiabaticQPE_Comparator

namespace AdiabaticQPE

/-- **Lemma 4 (Uniform derivative bounds for the normalized comparator)**,
arXiv:2605.22770v1, p. 13, Eqs. (58)–(59). For a Denjoy–Carleman clock `F` there are `C, R > 0`
(depending only on `q` and `F`) such that for every `ν ∈ (0, 1/2]`, every detuning `Δ` with
`d = |Δ| ∈ [ν, 1]` (either sign) and every `n ≥ 1`, the normalized comparator `K_Δ(z)` on
`[0, Z_Δ]` satisfies `‖K_Δ^{(n)}‖_∞ ≤ C R^n M_n`, `‖K_Δ^{(n)}‖₁ ≤ C R^n M_n` (58), derivatives and
the `L¹` norm in `z`, and `K_Δ^{(n)}(0) = K_Δ^{(n)}(Z_Δ) = 0` (59). `K_Δ` is smooth on `[0, Z_Δ]`. -/
theorem lemma_4 (q : ℝ) (hq : 1 < q) (F : ℝ → ℝ) (hF : IsDCClock q F) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ Δ : ℝ, ν ≤ |Δ| → |Δ| ≤ 1 →
      MatContDiffOn (normComparator ν F Δ) (Set.Icc 0 (gapTimeEnd ν F Δ)) ∧
      ∀ n : ℕ, 1 ≤ n →
        (∀ z ∈ Set.Icc (0 : ℝ) (gapTimeEnd ν F Δ),
          specNorm (matIterDerivWithin n (normComparator ν F Δ)
            (Set.Icc 0 (gapTimeEnd ν F Δ)) z) ≤ C * R ^ n * Mw q n) ∧
        (∫ z in (0 : ℝ)..gapTimeEnd ν F Δ,
          specNorm (matIterDerivWithin n (normComparator ν F Δ)
            (Set.Icc 0 (gapTimeEnd ν F Δ)) z)) ≤ C * R ^ n * Mw q n ∧
        matIterDerivWithin n (normComparator ν F Δ) (Set.Icc 0 (gapTimeEnd ν F Δ)) 0 = 0 ∧
        matIterDerivWithin n (normComparator ν F Δ) (Set.Icc 0 (gapTimeEnd ν F Δ))
          (gapTimeEnd ν F Δ) = 0 := by sorry

end AdiabaticQPE
