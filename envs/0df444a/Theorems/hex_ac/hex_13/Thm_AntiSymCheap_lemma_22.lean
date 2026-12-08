-- Prove2me | Theorems.hex_ac.hex_13.Thm_AntiSymCheap_lemma_22
-- name    : AntiSymCheap.lemma_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:35.879927+00:00
-- url     : https://prove2.me/theorems/ac138f64-c899-552a-9455-f667232ef0e1
-- title:
--   Lemma 22: the column-ordered Young-Yamanouchi vector $|\lambda^\diamond\rangle$ is fixed by $D_\lambda(A(\lambda'))$
-- statement:
--   For every partition $\lambda\vdash n$, the column-ordered standard tableau $\lambda^\diamond$ exists, and its Young-Yamanouchi basis vector satisfies $D_\lambda(A(\lambda'_1,\dots,\lambda'_{\lambda_1}))|\lambda^\diamond\rangle=|\lambda^\diamond\rangle$ (Eq. (107)). The tableau $\lambda^\diamond$ numbers the boxes down the first column, then the second, and so on. $D_\lambda$ is Young's orthogonal form, with $D_\lambda((i,i+1))|T\rangle=-|T\rangle$ when $i,i+1$ share a column (Eq. (108)).
--
--   Differences from the source:
--   - encoding: YY basis element |λ⋄⟩ → the standard basis vector of the published Young path T with IsColumnOrdered λ T (box (row i, column c) holds Σ_{j<c} λ′_j + i, 0-based); reason: the column-ordered tableau is unique, so the statement for every such T is the statement for λ⋄
--   - generalization: (existence of λ⋄ assumed) → also asserts that the column-ordered tableau exists; reason: an extra true conclusion; it rules out a vacuous universal statement
-- source:
--   arXiv:2610.06737v1, Lemma 22, p. 35

import Mathlib
import Definitions.hex_75.hex_6e.Def_AntiSymCheap_SchurWeyl

/-!
# Lemma 22

arXiv:2610.06737v1, Lemma 22, p. 35 (Appendix A).
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Lemma 22 (p. 35, Eq. (107)): for every partition `λ ⊢ n`, the column-ordered
Young-Yamanouchi basis vector `|λ⋄⟩` satisfies `D_λ(A(λ'_1, …, λ'_{λ_1}))|λ⋄⟩ = |λ⋄⟩`
(Young's orthogonal form). The first conjunct records that the column-ordered tableau exists. -/
theorem lemma_22 (n : ℕ) (μ : Partition n n) :
    (∃ T : YYBasis n μ.val, IsColumnOrdered μ.val T) ∧
      ∀ T : YYBasis n μ.val, IsColumnOrdered μ.val T →
        youngColAntisym n μ.val *ᵥ Pi.single T 1 = Pi.single T 1 := by sorry

end AntiSymCheap
