-- Prove2me | Theorems.hex_80.hex_83.Thm_LocalLindbladLearn_theorem_3_11
-- name    : LocalLindbladLearn.theorem_3_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:12.16882+00:00
-- url     : https://prove2.me/theorems/80830b91-48e0-548f-ba34-5fa85aa2e1d0
-- title:
--   Upper bound for local Lindbladian learning (corrected: $\log(2/\delta)$ in place of $\log(1/\delta)$)
-- statement:
--   There are absolute constants $C,C'>0$ and $c_0$ such that the following holds. Let $\mathcal L$ be an unknown $k$-local Lindbladian on $n\ge1$ qubits with local dynamical strength $\lambda_{\mathrm{loc}}\le\Lambda$, let $D\ge\mathfrak d_{\mathrm{dis}}$, and let $\varepsilon,\delta\in(0,1)$ with $\varepsilon<k\Lambda$. Run Algorithm 1 (constant $C$) with PTM accuracy $\eta=\varepsilon/K_{\mathrm{rec}}$, followed by Algorithm 2 if $K_{\mathrm{den}}\le K_{\mathrm{deg}}$ and Algorithm 3 otherwise; let $q=\lceil\log_2(2k\Lambda K_{\mathrm{rec}}/\varepsilon)\rceil$ and $N$ be the parameters of the Algorithm 1 run and $\mathcal K=k\log_2n+\log_2(2/\delta)$. Then:
--
--   1. with probability at least $1-\delta$,
--   $$\max_{a\in\mathcal P_{n,k}}|\hat h_a-h_a|\le\varepsilon\quad\text{and}\quad\max_{(b,c)\in\Gamma_k}|\hat\gamma_{bc}-\gamma_{bc}|\le\varepsilon;$$
--   2. the experiment count is $qN\le C'q^5\,3^{c_0k}K_{\mathrm{rec}}^2\frac{\Lambda^2}{\varepsilon^2}\mathcal K$;
--   3. the total evolution time is at most $C'q^5\,3^{c_0k}K_{\mathrm{rec}}^2\frac{\Lambda}{\varepsilon^2}\mathcal K$;
--   4. on every data set the classical processing uses at most $C'q^5\,3^{c_0k}K_{\mathrm{rec}}^2\frac{\Lambda^2}{\varepsilon^2}n^k\mathcal K$ operations.
--
--   Moreover $K_{\mathrm{rec}}=O(1)$ when the degree is bounded: for every $k$ and $d_0$ there is $C$ with $K_{\mathrm{rec}}\le C$ whenever $D\le d_0$; and $K_{\mathrm{rec}}=O(n^{k-1})$ unconditionally: for every $k\ge1$ there is $C_k$ with $K_{\mathrm{rec}}\le C_kn^{k-1}$ for all $n\ge1$ and all $D$.
--
--   Together with the lower bounds of Theorems 4.1 and 4.2 this shows that the experiment count and total evolution time are optimal up to logarithmic factors for fixed $k$ and bounded degree.
--
--   Differences from the source:
--   - correction: $\tilde O(\cdots(k\log n+\log\frac1\delta))$ in all three resource bounds → $k\log_2n+\log_2(2/\delta)$; reason: the proof (p. 35, PDF 37) takes the counts from Theorem 3.7 with $\eta=\varepsilon/K_{\mathrm{rec}}$, and Theorem 3.7 (p. 25, PDF 27) prints $\log\frac2\delta$; with $\log\frac1\delta$ the bounds fail at $n=1$, $\delta\to1$, where the right side tends to $0$ while $qN\ge1$, and for every algorithm the printed experiment bound fails at $n=k=\Lambda=1$, small $\varepsilon$, $\delta=1-96\varepsilon^3/\pi$ (a learner with fewer than one experiment succeeds with probability at most $48\varepsilon^3/\pi$ on some Hamiltonian $|h|_2\le\frac12$; DISPROOF.md)
--   - generalization: Algorithm 3 run with the dissipative site degree $\mathfrak d_{\mathrm{dis}}$ and $K_{\mathrm{deg}}=2\sum_{j<k}(2\mathfrak d_{\mathrm{dis}})^j$ → any input $D\ge\mathfrak d_{\mathrm{dis}}$, with $K_{\mathrm{deg}}$ computed from $D$; reason: the proof uses only that a candidate has at most $\mathfrak d_{\mathrm{dis}}\le D$ true aliases; $D=\mathfrak d_{\mathrm{dis}}$ is the paper's statement
--   - reading: "there exists an algorithm" → the explicit learner of the proof (Algorithm 1 at $\eta=\varepsilon/K_{\mathrm{rec}}$, then Algorithm 2 or 3); reason: the proof's witness; the statement for it implies the existential
--   - reading: $\tilde O(3^{O(k)}\cdots)$ → $\le C'q^5\,3^{c_0k}\cdots$ with absolute $C',c_0$ and $q=\lceil\log_2(2k\Lambda K_{\mathrm{rec}}/\varepsilon)\rceil$; reason: the hidden polylogarithmic factor is the power of $q$
--   - reading: "for a sufficiently large constant $C$" (Algorithm 1, line 3) → $\exists$ absolute $C>0$, chosen before $n,k,\Lambda,\varepsilon,\delta,\mathcal L$; reason: standard reading of an unspecified constant
--   - reading: classical processing time → the unit-cost operation count of Algorithm 1 plus the selected recovery algorithm (`learnerCost`), bounded on every data set; reason: the paper fixes no machine model; the count follows the proofs of Theorem 3.7 and Lemma 3.10
--   - reading: $K_{\mathrm{rec}}=O(1)$ when $\mathfrak d_{\mathrm{dis}}=O(1)$; $K_{\mathrm{rec}}=O(n^{k-1})$ → $\forall k,d_0\,\exists C\,\forall n,D\le d_0:K_{\mathrm{rec}}\le C$; $\forall k\ge1\,\exists C_k\,\forall n\ge1,D:K_{\mathrm{rec}}\le C_kn^{k-1}$; reason: $O(\cdot)$ for fixed $k$, as the paper says on p. 30
--   - reading: Section 3 standing assumption $\varepsilon<k\Lambda$ (p. 18) → hypothesis `ε < k * Λ`; reason: stated once at the top of Section 3; it makes $q\ge1$
--   - encoding: an $n$-qubit, $k$-local Lindbladian (with $n,k\ge1$ implicit) → hypotheses `1 ≤ n`, `1 ≤ k`; reason: nondegeneracy: excludes only the empty system and the Lindbladian with no terms
--   - encoding: estimates $\hat h_a$ → complex numbers $\frac i2(\hat\chi_{a0}-\hat\chi_{0a})$, error $|\hat h_a-h_a|$ in $\mathbb C$; reason: the algorithms output this formula; $\max_a$ ranges over the Hamiltonian terms $a\in\mathcal P_{n,k}$ of a $k$-local Lindbladian
--   - encoding: probability over the algorithm's randomness → finite sum over data sets of the product law of the independent shadow records; reason: same law
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Theorem 3.11, p. 34 (PDF 36); proof pp. 34–35 (PDF 36–37)

import Mathlib
import Definitions.hex_dc.hex_ef.Def_LocalLindbladLearn_PTM
import Definitions.hex_bc.hex_3e.Def_LocalLindbladLearn_FullLearner
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal
import Definitions.hex_53.hex_d9.Def_ArbLindbladLearn_Supplement_LocalStrengthLE

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement

namespace LocalLindbladLearn

/-- Theorem 3.11 (Upper bound for local Lindbladian learning, p. 34, PDF 36), arXiv:2606.20535v3.
There are absolute constants `C, C' > 0` and `c₀` such that the learner of the proof (Algorithm 1
with constant `C` at PTM accuracy `η = ε/K_rec`, then Algorithm 2 if `K_den ≤ K_deg` and
Algorithm 3 otherwise), given `n, k, Λ, ε, δ` and any `D ≥ 𝔡_dis`, on every unknown `k`-local
Lindbladian on `n` qubits with local dynamical strength at most `Λ` and every `ε, δ ∈ (0, 1)`
with `ε < kΛ`:
1. estimates every `h_a` (`a ∈ 𝒫_{n,k}`) and every `γ_bc` (`(b, c) ∈ Γ_k`) to error `ε`
   simultaneously with probability at least `1 − δ`;
2. uses `qN ≤ C' q⁵ 3^{c₀k} K_rec² (Λ²/ε²)(k log₂ n + log₂(2/δ))` experiments;
3. uses total evolution time `≤ C' q⁵ 3^{c₀k} K_rec² (Λ/ε²)(k log₂ n + log₂(2/δ))`;
4. uses `≤ C' q⁵ 3^{c₀k} K_rec² (Λ²/ε²) nᵏ (k log₂ n + log₂(2/δ))` classical operations;
here `q = ⌈log₂(2kΛK_rec/ε)⌉`. Moreover `K_rec` is bounded when the degree is bounded
(for fixed `k`), and `K_rec ≤ C_k n^{k−1}` for every `n ≥ 1`. -/
theorem theorem_3_11 :
    (∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ c₀ : ℕ,
      ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∀ Λ ε δ : ℝ, 0 < Λ → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ε < k * Λ → ∀ c : Coeffs n, IsLindbladCoeffs c → IsKLocal k c → LocalStrengthLE c Λ →
        ∀ D : ℕ, ddis k c ≤ D →
        let K := Krec n k D
        let q := learnerQ n k D Λ ε
        let N := learnerN C n k D Λ ε δ
        let L := (k : ℝ) * Real.logb 2 n + Real.logb 2 (2 / δ)
        1 - δ ≤ alg1Pr (gen c) q (alg1T k Λ) N
            (fun Dset =>
              (∀ a ∈ Pnk n k, ‖learnerH C n k D Λ ε δ Dset a - ((c.h a : ℝ) : ℂ)‖ ≤ ε) ∧
                ∀ p ∈ Gammak n k, ‖learnerGamma C n k D Λ ε δ Dset p.1 p.2 - c.γ p.1 p.2‖ ≤ ε) ∧
          (alg1Experiments q N : ℝ) ≤
            C' * (q : ℝ) ^ 5 * (3 : ℝ) ^ (c₀ * k) * K ^ 2 * (Λ ^ 2 / ε ^ 2) * L ∧
          alg1TotalTime q (alg1T k Λ) N ≤
            C' * (q : ℝ) ^ 5 * (3 : ℝ) ^ (c₀ * k) * K ^ 2 * (Λ / ε ^ 2) * L ∧
          ∀ Dset : Alg1Data n q N, (learnerCost C n k D Λ ε δ Dset : ℝ) ≤
            C' * (q : ℝ) ^ 5 * (3 : ℝ) ^ (c₀ * k) * K ^ 2 * (Λ ^ 2 / ε ^ 2) * (n : ℝ) ^ k * L) ∧
    (∀ k d₀ : ℕ, ∃ C : ℝ, ∀ n D : ℕ, D ≤ d₀ → Krec n k D ≤ C) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ D : ℕ, Krec n k D ≤ C * (n : ℝ) ^ (k - 1)) := by sorry

end LocalLindbladLearn
