-- Prove2me | Theorems.hex_72.hex_c6.Thm_RealQT_proposition_A_3
-- name    : RealQT.proposition_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:44.311488+00:00
-- url     : https://prove2.me/theorems/72c65131-ae71-5b02-b2ed-764a4d2decea
-- title:
--   Proposition A.3 — $\bar\Gamma$ maps Hermitian matrices onto $SY_d(\mathbb R)$
-- statement:
--   For every $A\in\mathbb C^{d\times d}$,
--
--   $$
--   A^\dagger=A\iff \bar\Gamma\{A\}=\bar\Gamma\{A\}^T\ \wedge\ J_d\bar\Gamma\{A\}=\bar\Gamma\{A\}J_d,\qquad J_d=J\otimes_K\mathbb 1_d,
--   $$
--
--   and the image of the real subspace of Hermitian matrices under $\bar\Gamma$ is exactly the set $SY_d(\mathbb R)$ of special symmetric matrices.
--
--   This identifies the real matrices that are images of quantum observables.
--
--   Differences from the source:
--   - reading: $\mathrm{Herm}_n(\mathbb C)$ → Hermitian $d\times d$ matrices; reason: the statement is about $\mathbb C^{d\times d}$; the subscript $n$ is a notational slip
--   - encoding: $\mathbb C^{d\times d}$ and $\mathbb R^{2d\times2d}$ → matrices indexed by a finite type $\iota$ and by $\{0,1\}\times\iota$; reason: standard basis, phase factor first
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 24 (PDF p. 24), Proposition A.3, eq. (21)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Proposition A.3** (eq. (21), p. 24). A complex matrix `A` is Hermitian iff `Γ̄{A}` is symmetric
and commutes with `J_d = J ⊗ 1_d`, i.e. iff `Γ̄{A} ∈ SY_d(ℝ)`; and the image of the Hermitian
matrices under `Γ̄` is exactly `SY_d(ℝ)`. -/
theorem proposition_A_3 {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ A : Matrix ι ι ℂ, A.IsHermitian ↔ IsSpecialSymm (stdMap A)) ∧
    stdMap '' {A : Matrix ι ι ℂ | A.IsHermitian} =
      {X : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ | IsSpecialSymm X} := by sorry

end RealQT
