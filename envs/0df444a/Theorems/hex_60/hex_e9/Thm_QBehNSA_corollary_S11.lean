-- Prove2me | Theorems.hex_60.hex_e9.Thm_QBehNSA_corollary_S11
-- name    : QBehNSA.corollary_S11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:13:28.785158+00:00
-- url     : https://prove2.me/theorems/60e91b38-99cc-5afa-9845-e0318036d4b2
-- title:
--   Corollary S11 — no $C$ between $\mathcal C_q$ and $\mathcal C_{qc}$ has a finite semialgebraic lift or an exact finite semidefinite representation
-- statement:
--   If $\mathcal C_q\subseteq C\subseteq\mathcal C_{qc}$, then $C$ is not the projection of a semialgebraic set in any finite-dimensional real space: there are no $r$ and semialgebraic $Z\subseteq\mathbb R^{64}\times\mathbb R^r$ with $C=\{p:\exists z\in\mathbb R^r,\ (p,z)\in Z\}$. In particular, $C$ has no exact finite semidefinite representation (finitely many affine linear matrix inequalities with Hermitian coefficient matrices together with affine equalities), with arbitrary real coefficients and finitely many auxiliary variables.
--
--   Differences from the source:
--   - encoding: inputs $i,j\in\{1,2,3,4\}$, outputs $a,b\in\{0,1\}$, $p\in\mathbb R^{64}$ with the Euclidean topology → inputs `Fin 4` $=\{0,\dots,3\}$, outputs `Fin 2`, $p$ a function on `Fin 2 × Fin 2 × Fin 4 × Fin 4` with the product topology; reason: relabelling of the inputs; the product topology on $\mathbb R^{64}$ is the Euclidean topology
--   - encoding: an arbitrary complex Hilbert space in $\mathcal C_{qc}$ → a complete complex inner product space `H : Type` (universe 0); reason: every Hilbert space is unitarily equivalent to $\ell^2(I)$ for a set $I$ in `Type`, so the set is unchanged
--   - encoding: the projection of a semialgebraic set in any finite-dimensional real space → a coordinate projection $\{p:\exists z\in\mathbb R^r,(p,z)\in Z\}$ of a semialgebraic $Z\subseteq\mathbb R^{64+r}$; reason: this is the paper's form, Eq. (16); a linear projection onto $\mathbb R^{64}$ is a coordinate projection after a linear change of coordinates, which preserves semialgebraicity
--   - encoding: an exact finite semidefinite representation with arbitrary real coefficients → finitely many affine LMIs of one common size with complex Hermitian coefficient matrices and finitely many real affine equalities in $(p,z)$; reason: the proof (p. 11) treats real symmetric and complex Hermitian constraints together with affine equalities; smaller blocks are padded with zeros, which preserves positive semidefiniteness
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Corollary S11, p. 11

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_9d.hex_30.Def_QBehNSA_Semialgebraic

namespace QBehNSA

/-- **Corollary S11.** arXiv:2609.18865v1, Corollary S11, p. 11. If `C_q ⊆ C ⊆ C_qc`, then `C` is
not the projection of a semialgebraic set in any finite-dimensional real space
`ℝ⁶⁴ × ℝ^r`. In particular, `C` has no exact finite semidefinite representation (finitely many
affine Hermitian LMIs and affine equalities), with arbitrary real coefficients and finitely many
auxiliary variables. -/
theorem corollary_S11 (C : Set (Behavior (Fin 4) (Fin 4) 2 2))
    (h1 : Cq (Fin 4) (Fin 4) 2 2 ⊆ C) (h2 : C ⊆ Cqc (Fin 4) (Fin 4)) :
    ¬ IsSemialgebraicProjection C ∧ ¬ HasSDPRepresentation C := by sorry

end QBehNSA
