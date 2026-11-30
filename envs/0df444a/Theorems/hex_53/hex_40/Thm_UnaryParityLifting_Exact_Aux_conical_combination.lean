-- Prove2me | Theorems.hex_53.hex_40.Thm_UnaryParityLifting_Exact_Aux_conical_combination
-- name    : UnaryParityLifting.Exact.Aux.conical_combination
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:45.432899+00:00
-- url     : https://prove2.me/theorems/5340c724-e0f5-4f46-b369-257e78396302
-- title:
--   Nonnegative combinations of conical juntas
-- statement:
--   Let $J_i$ ($i\in s$, a finite index set) be conical juntas on the variables $V$ and let $c_i\ge0$. Then the combination $\sum_{i\in s}c_iJ_i$ is a conical junta $J'$ (after collecting identical terms) such that
--
--   1. $J'(x)=\sum_i c_iJ_i(x)$ for every $x\in\{0,1\}^V$;
--   2. its coefficient sum is $\sum_i c_i\cdot\mathrm{mass}(J_i)$;
--   3. if every $J_i$ with $c_i\neq0$ has conical degree at most $R$, so does $J'$;
--   4. its polynomial is $\sum_ic_i$ times the polynomial of $J_i$.
--
--   This is the "collect identical terms" step used in Lemma 3.8 (Step 2), Lemma 4.1 ($J=\sum_jb_jJ_j$) and Theorem 4.3.
-- source:
--   Alekseev, Lifting to Unary Sherali–Adams over Parities, STOC 2027 submission #567 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/567.pdf, pp.12–15, Lemma 3.8 Step 2, Lemma 4.1, proof of Theorem 4.3

import Mathlib
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations

namespace UnaryParityLifting.Exact.Aux

theorem conical_combination {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*}
    (s : Finset ι) (c : ι → NNReal) (J : ι → ConicalRepresentation V) :
    ∃ J' : ConicalRepresentation V,
      (∀ x, J'.value x = ∑ i ∈ s, (c i : ℝ) * (J i).value x) ∧
      J'.mass = ∑ i ∈ s, (c i : ℝ) * (J i).mass ∧
      (∀ R, (∀ i ∈ s, c i ≠ 0 → (J i).DegreeLE R) → J'.DegreeLE R) ∧
      J'.polynomial = ∑ i ∈ s, MvPolynomial.C (c i : ℝ) * (J i).polynomial := by sorry

end UnaryParityLifting.Exact.Aux
