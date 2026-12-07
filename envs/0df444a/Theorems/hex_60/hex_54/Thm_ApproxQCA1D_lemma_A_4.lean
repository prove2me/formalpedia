-- Prove2me | Theorems.hex_60.hex_54.Thm_ApproxQCA1D_lemma_A_4
-- name    : ApproxQCA1D.lemma_A_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:02.216526+00:00
-- url     : https://prove2.me/theorems/6054792c-cb7f-5caf-831a-872a3195139d
-- title:
--   Lemma A.4 — projections for near-inclusions
-- statement:
--   There is a universal constant $c$ such that the following holds. Let $A,B\subseteq M$ be unital subalgebras of a finite-dimensional C\*-algebra $M$, with Hilbert–Schmidt projections $P_A,P_B$. If $B\subset_\varepsilon A$, then, as maps $M\to M$,
--   $$\|P_AP_B-P_B\|_{cb}\le c\varepsilon,\qquad \|P_BP_A-P_B\|_{cb}\le c\varepsilon .$$
--
--   This converts near inclusions of algebras into estimates on conditional expectations (Eq. (5.3)), the form in which they enter the rounding theorem.
--
--   Differences from the source:
--   - reading: a finite-dimensional C*-algebra M with the Hilbert–Schmidt projections P_A, P_B (trace of M not specified) → M a unital ∗-subalgebra of a full matrix algebra Matrix ι ι ℂ = B(ℂ^ι); P_A the orthogonal projection for ⟨x,y⟩ = tr(x* y) of B(ℂ^ι), the maps acting on M; reason: 'Hilbert–Schmidt' refers to operators on a Hilbert space; every finite-dimensional C*-algebra has a faithful unital representation, and for the paper's use (M = A_Ω, a factor) the trace is unique
--   - encoding: ‖f‖_cb = sup over arbitrary algebras C of ‖f ⊗ id_C‖ → for every k and every X ∈ M_k(V), ‖(id_{M_k} ⊗ f)(X)‖ ≤ c‖X‖ (CBNormLE); reason: the supremum over all C equals the supremum over the matrix amplifications M_k (finite-dimensional C embed unitally in some M_k)
-- source:
--   D. Ranard, M. Walter, F. Witteveen, Approximate QCAs in one dimension using approximate algebras, arXiv:2603.08702v1, p. 17, Lemma A.4 (Eq. (A.2))

import Mathlib
import Definitions.hex_9c.hex_80.Def_ApproxQCA1D_OpAlg

open scoped Matrix.Norms.L2Operator

namespace ApproxQCA1D

/-- Lemma A.4 (arXiv:2603.08702v1, p. 17). There is a universal constant `c` such that for unital
subalgebras `A, B` of a finite-dimensional C*-algebra `M` (realised in `Matrix ι ι ℂ`), if
`B ⊂_ε A` then `‖P_A P_B - P_B‖_cb ≤ c ε` and `‖P_B P_A - P_B‖_cb ≤ c ε`, the maps acting on `M`. -/
theorem lemma_A_4 : ∃ c : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (M A B : StarSubalgebra ℂ (Matrix ι ι ℂ)), A ≤ M → B ≤ M → ∀ ε : ℝ,
    NearIncl (B : Set (Matrix ι ι ℂ)) (A : Set (Matrix ι ι ℂ)) ε →
    CBNormLE M (fun x => hsProjAlg A (hsProjAlg B x) - hsProjAlg B x) (c * ε) ∧
      CBNormLE M (fun x => hsProjAlg B (hsProjAlg A x) - hsProjAlg B x) (c * ε) := by sorry

end ApproxQCA1D
