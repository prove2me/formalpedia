-- Prove2me | Theorems.hex_6a.hex_c6.Thm_UnaryParityLifting_Exact_Aux_junta_representation
-- name    : UnaryParityLifting.Exact.Aux.junta_representation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:32.385957+00:00
-- url     : https://prove2.me/theorems/6ac6f86c-b7d5-4cb7-9549-479f907eec58
-- title:
--   Truth-table conical representation of a nonnegative junta
-- statement:
--   Let $f:\{0,1\}^V\to\mathbb R_{\ge0}$ depend only on the coordinates in $U\subseteq V$. Expanding $f$ by its truth table on $U$,
--   $$f(x)=\sum_{\alpha\in\{0,1\}^U}f(\alpha)\,\mathbf 1[x_U=\alpha],$$
--   expresses $f$ as a conical junta whose terms have degree $|U|$ and whose coefficient sum is
--   $$\sum_{\alpha\in\{0,1\}^U}f(\alpha)=2^{|U|-|V|}\sum_{x\in\{0,1\}^V}f(x).$$
--
--   This is the truth-table expansion used in Lemma 3.8 (Step 2: $h_\sigma(z)=\sum_\alpha h_\sigma(\alpha)\mathbf 1[z_{T_\sigma}=\alpha]$) and in Lemma 4.2 ("its truth table expresses it as a nonnegative combination of terms on $U$").
--
--   **Formalization Note** The coefficient-sum identity is stated multiplied out: $\mathrm{mass}(J)\cdot2^{|V|}=2^{|U|}\sum_xf(x)$.
-- source:
--   Alekseev, Lifting to Unary Sherali–Adams over Parities, STOC 2027 submission #567 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/567.pdf, p.12 (Lemma 3.8 Step 2) and p.14 (proof of Lemma 4.2)

import Mathlib
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations

namespace UnaryParityLifting.Exact.Aux

theorem junta_representation {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (f : (V → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hU : ∀ x y : V → Bool, (∀ v ∈ U, x v = y v) → f x = f y) :
    ∃ J : ConicalRepresentation V, J.DegreeLE U.card ∧ (∀ x, J.value x = f x) ∧
      J.mass * (2 : ℝ) ^ Fintype.card V = (2 : ℝ) ^ U.card * ∑ x, f x := by sorry

end UnaryParityLifting.Exact.Aux
