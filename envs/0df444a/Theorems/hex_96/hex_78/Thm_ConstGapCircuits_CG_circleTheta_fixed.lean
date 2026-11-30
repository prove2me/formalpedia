-- Prove2me | Theorems.hex_96.hex_78.Thm_ConstGapCircuits_CG_circleTheta_fixed
-- name    : ConstGapCircuits.CG.circleTheta_fixed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:02:00.751138+00:00
-- url     : https://prove2.me/theorems/96789dd9-7e17-5d2e-b736-a62c413878d2
-- title:
--   Fixed vectors of a Pauli circle subgroup
-- statement:
--   Let $n\ge1$, $P$ a non-identity Pauli string and $\rho$ a continuous unitary representation of $\mathrm{SU}(2^n)$. Let $H_P=\{e^{i\theta P}:\theta\in\mathbb R/2\pi\mathbb Z\}$ (as in (1.22) of the source). A vector $v$ is fixed by $H_P$ if and only if $\rho(U)v=v$ for every $U\in\mathrm{SU}(2^n)$ of the form $e^{i\theta P}$.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), eq. (1.22), Definition 1.2

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.circleTheta_fixed (n : ℕ) (hn : 1 ≤ n) (p : PauliIndex n) (ρ : UnitaryRep (SU n))
    (v : Fin ρ.dim → ℂ) :
    (∀ k ∈ thetaSubgroup (MonoidHom.id (SU n)) circleAngles p.val,
      (Matrix.mulVec (ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v) ↔
    ∀ U : SU n, (∃ θ : ℝ, (U : Mat n) = rotation p.val θ) → (Matrix.mulVec (ρ.hom U : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v := by sorry

end ConstGapCircuits
