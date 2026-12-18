-- Prove2me | Theorems.hex_a0.hex_f9.Thm_QNonlinSingle_lemma_S13
-- name    : QNonlinSingle.lemma_S13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:43.675774+00:00
-- url     : https://prove2.me/theorems/a0f977c0-564e-5a00-bc51-5224c616b369
-- title:
--   Lemma S13 — Step 11 of Algorithm S2 propagates errors linearly (corrected: cη ≤ tr(O) for a fixed c > 0, t ≥ 1)
-- statement:
--   For every integer $t\ge1$ and every $c>0$ there is $C_{t,c}>0$ such that for every $d=2^n$, state $\rho$, observable $O\succeq0$, $0<\eta<1$ with $c\,\eta\le\operatorname{tr}(O)$, and reals $\hat p_k$ ($k=2..t$, $\hat p_1=1$), $\hat\xi^O_k$ ($k=1..t$) with $|\hat p_k-p_k|\le\eta/\operatorname{tr}(O)$ and $|\hat\xi^O_k-\xi^O_k|\le\eta$, the estimates $\hat o_k$ of Step 11 of Algorithm S2 (sequential inversion of (S45) with $o_0=\operatorname{tr}(O)$) satisfy $|\hat o_k-\operatorname{tr}(O\rho^k)|\le C_{t,c}\eta$ for $k=1,\dots,t$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - reading: |ô_k − tr(Oρ^k)| = O(·) for a constant integer k independent of d → ∃ C > 0 depending only on the order, ∀ d = 2^n, ρ, N_M (and O): ≤ C · (·); reason: the O(·) constants in the proofs depend only on k; small d is absorbed into C
--   - reading: 'Suppose k > 1 is a constant integer' while the estimates are indexed by k = 1, …, t → t ≥ 1 is the constant order; reason: notation slip: the lemma's order is t (cf. Lemma S10 and Proposition 2, t ≥ 1)
--   - encoding: Step 11 substitutes the estimates into (S45) and solves → ô = invXi tr(O) p̃ ξ̂ (the recursion analogous to (S77)) with p̃_1 = 1; reason: the paper's solved form
--   - correction: any O ≥ 0 → for every fixed c > 0, added premise cη ≤ tr(O), constant C = C(t, c); reason: false as printed: for t = 3, ρ = |0⟩⟨0|, O = η³|0⟩⟨0| (tr O = η³), ξ̂_1 = ξ_1 + η, p̂_2 = p_2 + η/tr(O), all other estimates exact, the inversion gives ô_3 − tr(Oρ³) = −η²/tr(O) − η tr(Oρ)/(2tr(O)) + η(1 − p_2) = −1/η − η/2, not O(η); the cross term (p̂_2 − p_2)(ô_1 − o_1) = (η/tr O)·2η is O(η) uniformly exactly when tr(O)/η is bounded below; the only use (Proposition S2) has tr(O) ≥ 1 > η. Excluded: only the regime tr(O)/η → 0 (no uniform constant over it), and O = 0, where η/tr(O) is undefined
-- source:
--   arXiv:2605.09958v2, Lemma S13, SM p. 16 (PDF 26)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S13, SM p. 16 (PDF 26), corrected: for `t ≥ 1` (printed
`k > 1`), `O ≥ 0` and any fixed `c > 0`, under the added premise `cη ≤ tr(O)` (the printed claim
fails when `tr(O)/η → 0`), if `|p̂_k − p_k| ≤ η/tr(O)` (`k = 2, …, t`) and `|ξ̂^O_k − ξ^O_k| ≤ η`
(`k = 1, …, t`), then Step 11 of Algorithm S2 (inversion of (S45) with `o₀ = tr(O)`, `p̂_1 = 1`)
gives `|ô_k − tr(Oρ^k)| = O(η)` for `k = 1, …, t`, the constant depending only on `t` and `c`. -/
theorem lemma_S13 (t : ℕ) (ht : 1 ≤ t) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (η : ℝ) (ph ξh : ℕ → ℝ),
      IsDensity ρ → O.PosSemidef → 0 < η → η < 1 → c * η ≤ O.trace.re →
      (∀ k ∈ Finset.Icc 2 t, |ph k - moment ρ k| ≤ η / O.trace.re) →
      (∀ k ∈ Finset.Icc 1 t, |ξh k - xi ρ O k| ≤ η) →
      let pfull : ℕ → ℝ := fun k => if k = 1 then 1 else ph k
      ∀ k ∈ Finset.Icc 1 t, |invXi O.trace.re pfull ξh k - obsMoment O ρ k| ≤ C * η := by sorry

end QNonlinSingle
