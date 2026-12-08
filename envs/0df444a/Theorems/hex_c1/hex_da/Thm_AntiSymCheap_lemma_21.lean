-- Prove2me | Theorems.hex_c1.hex_da.Thm_AntiSymCheap_lemma_21
-- name    : AntiSymCheap.lemma_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:35.813491+00:00
-- url     : https://prove2.me/theorems/c1da718e-cee0-5716-a050-488a945a00b4
-- title:
--   Lemma 21: $D_\lambda(A(\lambda'_1,\dots,\lambda'_{\lambda_1}))$ is a rank-one projector
-- statement:
--   For every $n$ and every partition $\lambda\vdash n$, let $M=D_\lambda(A(\lambda'_1,\dots,\lambda'_{\lambda_1}))$, in Young's orthogonal form on $V_\lambda$. Then $M^2=M$, $M^\dagger=M$ and $\operatorname{rank}M=1$. Equivalently, the vectors fixed by $M$ form a line, spanned by a unit vector $|0_\lambda\rangle$ that is unique up to phase (Eq. (98)).
--
--   Differences from the source:
--   - reading: "there is a unique element |0_λ⟩ ∈ V_λ with D_λ(A(λ′))|0_λ⟩ = |0_λ⟩" → the paper's equivalent form: D_λ(A(λ′)) is a rank-one projector (M² = M, Mᴴ = M, rank M = 1), i.e. the fixed vectors form a line; reason: taken literally uniqueness fails (every multiple of |0_λ⟩ is fixed); the fixed line is unique, and its unit vector up to phase
--   - encoding: D_λ, the irreducible representation on V_λ → Young's orthogonal form on the Young-Yamanouchi basis (published P78 adjacent-transposition matrices, extended along a word); reason: rank, idempotence and self-adjointness do not depend on the orthonormal realization of V_λ
--   - reading: "projector" → orthogonal projector (Mᴴ = M); reason: Young's orthogonal form is unitary and A(λ′) is self-adjoint, so the projector is orthogonal; this is the sense of |0_λ⟩⟨0_λ| in Eq. (80)
-- source:
--   arXiv:2610.06737v1, Lemma 21, p. 33

import Mathlib
import Definitions.hex_75.hex_6e.Def_AntiSymCheap_SchurWeyl

/-!
# Lemma 21

arXiv:2610.06737v1, Lemma 21, p. 33 (Appendix A).
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Lemma 21 (p. 33, Eq. (98)): for every partition `λ ⊢ n`, the matrix
`D_λ(A(λ'_1, …, λ'_{λ_1}))` (Young's orthogonal form) is a rank one (orthogonal) projector;
equivalently, the vectors of `V_λ` it fixes form a line, spanned by a unit vector `|0_λ⟩` that is
unique up to phase. -/
theorem lemma_21 (n : ℕ) (μ : Partition n n) :
    let M := youngColAntisym n μ.val
    M * M = M ∧ Mᴴ = M ∧ M.rank = 1 := by sorry

end AntiSymCheap
