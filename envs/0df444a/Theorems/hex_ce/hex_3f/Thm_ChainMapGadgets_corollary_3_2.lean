-- Prove2me | Theorems.hex_ce.hex_3f.Thm_ChainMapGadgets_corollary_3_2
-- name    : ChainMapGadgets.corollary_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T03:29:02.275243+00:00
-- url     : https://prove2.me/theorems/ce3f79c0-be05-5b4b-9c69-53c8c766429f
-- title:
--   Corollary 3.2 — vec restricts to a linear isomorphism $\mathrm{Hom}_1(B,A)\cong\ker P$
-- statement:
--   Let $A$, $B$ be CSS codes, $N_B$ any matrix whose columns form a basis of $\ker\partial_1^B$ and $U_A$ any matrix whose columns form a basis of $\ker((\partial_2^A)^{\mathsf T})$, and $P=\begin{pmatrix}N_B^{\mathsf T}\otimes\partial_1^A\\(\partial_2^B)^{\mathsf T}\otimes U_A^{\mathsf T}\end{pmatrix}$ (19). Then the restricted vectorisation map $\operatorname{vec}|_{\mathrm{Hom}_1(B,A)}:\mathrm{Hom}_1(B,A)\to\ker P$ is a linear isomorphism (20).
--
--   Differences from the source:
--   - encoding: "under fixed bases": $N_B$, $U_A$ with columns forming bases → every pair of matrices (of any widths) whose columns are linearly independent and span the respective kernel; reason: the statement is quantified over all choices, as in the paper; the widths are then the kernel dimensions
--   - encoding: $\operatorname{vec}$, Kronecker products → as in Theorem 3.1 (Mathlib `Matrix.vec`, pair-indexed Kronecker products); reason: same coordinates
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Corollary 3.2, p. 7

import Mathlib
import Definitions.hex_ee.hex_80.Def_ChainMapGadgets_Vectorisation

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-- **Corollary 3.2** (arXiv:2607.02482v1, Corollary 3.2, p. 7). Under fixed bases and
vectorisation convention, the restricted vectorisation map `vec|_{Hom₁(B,A)} : Hom₁(B, A) ≅ ker P`
(20) is a linear isomorphism, where `P = [[N_Bᵀ ⊗ ∂₁^A], [(∂₂^B)ᵀ ⊗ U_Aᵀ]]` (19), `N_B` is a
matrix whose columns form a basis of `ker ∂₁^B` and `U_A` a matrix whose columns form a basis of
`ker((∂₂^A)ᵀ)` (p. 6).

Stated for every such pair of basis matrices (of any widths `kN`, `kU`; the basis hypotheses force
them to be the dimensions of the kernels): there is an `𝔽₂`-linear equivalence from `Hom₁(B, A)`
onto `ker P` whose underlying function is `vec` (column-stacking). -/
theorem corollary_3_2 (A B : CSSCode) {kN kU : ℕ} (NB : Matrix (Fin B.n) (Fin kN) (ZMod 2))
    (UA : Matrix (Fin A.n) (Fin kU) (ZMod 2))
    (hNB : IsColumnBasis (LinearMap.ker (mulVecLin B.HX)) NB)
    (hUA : IsColumnBasis (LinearMap.ker (mulVecLin (A.HZᵀ)ᵀ)) UA) :
    ∃ e : Hom1 B A ≃ₗ[ZMod 2] LinearMap.ker (mulVecLin (matP B A NB UA)),
      ∀ γ1 : Hom1 B A,
        (e γ1 : Fin B.n × Fin A.n → ZMod 2) = vec (γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) := by sorry

end ChainMapGadgets
