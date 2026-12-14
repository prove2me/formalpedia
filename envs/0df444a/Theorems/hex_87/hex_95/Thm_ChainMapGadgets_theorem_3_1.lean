-- Prove2me | Theorems.hex_87.hex_95.Thm_ChainMapGadgets_theorem_3_1
-- name    : ChainMapGadgets.theorem_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T03:29:14.011363+00:00
-- url     : https://prove2.me/theorems/87953bdb-7243-5198-9706-49160deb979e
-- title:
--   Theorem 3.1 — the vectorisation $\mathcal V$ is a linear isomorphism $\mathrm{Hom}_{\mathrm{Ch}}(B,A)\cong\ker M$
-- statement:
--   Let $A$, $B$ be CSS codes and
--   $$M=\begin{pmatrix}I_{r_Z^B}\otimes(H_Z^A)^{\mathsf T}&H_Z^B\otimes I_{n_A}&0\\0&I_{n_B}\otimes H_X^A&(H_X^B)^{\mathsf T}\otimes I_{r_X^A}\end{pmatrix}$$
--   the binary matrix of (14). Then the vectorisation map $\mathcal V:(\gamma_2,\gamma_1,\gamma_0)\mapsto(\operatorname{vec}\gamma_2,\operatorname{vec}\gamma_1,\operatorname{vec}\gamma_0)$ (15), $\operatorname{vec}$ column-stacking, is a linear isomorphism $\mathrm{Hom}_{\mathrm{Ch}}(B,A)\xrightarrow{\cong}\ker M$ (16): there is an $\mathbb F_2$-linear equivalence from $\mathrm{Hom}_{\mathrm{Ch}}(B,A)$ onto $\ker M$ whose underlying map is $\mathcal V$.
--
--   Differences from the source:
--   - encoding: $\operatorname{vec}X\in\mathbb F_2^{mn}$ (columns stacked) and block vectors $(\operatorname{vec}\gamma_2,\operatorname{vec}\gamma_1,\operatorname{vec}\gamma_0)$ → Mathlib's `Matrix.vec` indexed by (column, row) pairs, Kronecker products indexed by pairs, block vectors and block matrices indexed by sum types; reason: a reindexing of the same coordinates; Mathlib's `kronecker_mulVec_vec` is the paper's identity (11)
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Theorem 3.1, p. 6

import Mathlib
import Definitions.hex_ee.hex_80.Def_ChainMapGadgets_Vectorisation

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-- **Theorem 3.1** (arXiv:2607.02482v1, Theorem 3.1, p. 6). Let `M` be the matrix defined
in (14),
`M = [[I_{r_Z^B} ⊗ (H_Z^A)ᵀ, H_Z^B ⊗ I_{n_A}, 0], [0, I_{n_B} ⊗ H_X^A, (H_X^B)ᵀ ⊗ I_{r_X^A}]]`.
Then the vectorisation map `𝒱 : (γ₂, γ₁, γ₀) ↦ (vec γ₂, vec γ₁, vec γ₀)` (15) is a linear
isomorphism `Hom_Ch(B, A) ≅ ker M` (16).

Stated as: there is an `𝔽₂`-linear equivalence from `Hom_Ch(B, A)` onto `ker M` whose underlying
function is `𝒱`. `vec` is column-stacking (`Matrix.vec`), `M` is `matM` built from Kronecker
products exactly as in (14). -/
theorem theorem_3_1 (A B : CSSCode) :
    ∃ e : HomCh B A ≃ₗ[ZMod 2] LinearMap.ker (mulVecLin (matM B A)),
      ∀ γ : HomCh B A, (e γ : ((Fin B.rZ × Fin A.rZ) ⊕ (Fin B.n × Fin A.n)) ⊕
        (Fin B.rX × Fin A.rX) → ZMod 2) = vecV B A γ := by sorry

end ChainMapGadgets
