-- Prove2me | Theorems.hex_c9.hex_f6.Thm_NLTMGauged_fact_1
-- name    : NLTMGauged.fact_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:38.157069+00:00
-- url     : https://prove2.me/theorems/c9f65537-6c29-511e-825c-e4879aef6326
-- title:
--   Fact 1 — Chebyshev filter: a degree-⌈(√s/2) ln(2/a)⌉ polynomial in Σ(I − Π_j) approximates the kernel projector to accuracy a
-- statement:
--   Let $\Pi_1,\dots,\Pi_s$ be commuting orthogonal projectors on a finite-dimensional Hilbert space, $H_P:=\sum_{j=1}^s(I-\Pi_j)$, and $P$ the orthogonal projector onto $\ker H_P$. For $0<a<1/2$ there is a real polynomial $f$ of degree at most $L_s(a):=\lceil(\sqrt s/2)\ln(2/a)\rceil$ with $f(0)=1$ and $\|f(H_P)-P\|_\infty\le a$. Moreover, $f(H_P)$ is a linear combination of products of at most $L_s(a)$ of the projectors $\Pi_j$.
--
--   Differences from the source:
--   - encoding: f(H_P) is a linear combination of products of at most L_s(a) of the Π_j → f(H_P) lies in the ℂ-span of the ordered products (l.map Π).prod over lists l of indices with length ≤ L_s(a) (the empty product is I); reason: same set of operators
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Fact 1, p. 16

import Mathlib
import Definitions.hex_4f.hex_67.Def_NLTMGauged_Qudit

open Matrix

namespace NLTMGauged

/-- **Fact 1** (arXiv:2609.40220v1, p. 16). Let `Π_1, …, Π_s` be commuting orthogonal projectors,
`H_P := Σ_j (I − Π_j)` and `P` the projector onto `ker H_P`. For `0 < a < 1/2` there is a real
polynomial `f` of degree at most `L_s(a) := ⌈(√s/2) ln(2/a)⌉` with `f(0) = 1` and
`‖f(H_P) − P‖_∞ ≤ a`; moreover `f(H_P)` is a linear combination of products of at most `L_s(a)`
of the projectors `Π_j`. -/
theorem fact_1 {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (Pr : Fin s → Matrix ι ι ℂ)
    (hPr : ∀ j, IsOrthProj (Pr j)) (hcomm : ∀ j j', Pr j * Pr j' = Pr j' * Pr j)
    (a : ℝ) (ha0 : 0 < a) (ha : a < 1 / 2) :
    ∃ f : Polynomial ℝ,
      f.natDegree ≤ ⌈Real.sqrt s / 2 * Real.log (2 / a)⌉₊ ∧ f.eval 0 = 1 ∧
      opNorm (Polynomial.aeval (∑ j, (1 - Pr j)) f - projOnto (matKer (∑ j, (1 - Pr j)))) ≤ a ∧
      Polynomial.aeval (∑ j, (1 - Pr j)) f ∈
        Submodule.span ℂ {X | ∃ l : List (Fin s),
          l.length ≤ ⌈Real.sqrt s / 2 * Real.log (2 / a)⌉₊ ∧ X = (l.map Pr).prod} := by sorry

end NLTMGauged
