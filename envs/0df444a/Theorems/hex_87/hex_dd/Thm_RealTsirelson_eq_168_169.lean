-- Prove2me | Theorems.hex_87.hex_dd.Thm_RealTsirelson_eq_168_169
-- name    : RealTsirelson.eq_168_169
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:32.854551+00:00
-- url     : https://prove2.me/theorems/87ddd893-8e52-55dd-ae4d-2f9bbbe93d1c
-- title:
--   Equations (168)–(169) — $\Gamma(a_j^\dagger)=\tilde a_j^T$ and the CAR hold over the reals
-- statement:
--   **Equations (168)–(169) (Section 4.3.2).** Let $a_1,\dots,a_m$ be the annihilation operators of $m$ fermionic modes on the Fock space $F_m$ and $\tilde a_j=\Gamma(a_j)$. Then the realified creation operator is the transpose of the realified annihilation operator, $\Gamma(a_j^\dagger)=\tilde a_j^T$ (168), and the canonical anticommutation relations hold over the reals (169):
--   $$\{\tilde a_i,\tilde a_j\}=0,\qquad\{\tilde a_i^T,\tilde a_j^T\}=0,\qquad\{\tilde a_i,\tilde a_j^T\}=\delta_{ij}1_{2d_m}.$$
--
--   Differences from the source:
--   - encoding: the annihilation operators $a_j$ on $F_m$ → the Jordan–Wigner matrices $Z^{\otimes(j-1)}\otimes\sigma_-\otimes1^{\otimes(m-j)}$ in the occupation basis `Fin m → Fin 2` (Eq. (225)); reason: this is the source's own matrix representation of the $a_j$ (Appendix A, Eqs. (223)–(225))
-- source:
--   arXiv:2610.06767v1, Equations (168)-(169) (Section 4.3.2), p. 38

import Mathlib
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion

open scoped Kronecker Matrix

namespace RealTsirelson

/-- **Equations (168)–(169)** (Section 4.3.2, arXiv:2610.06767v1, p. 38). For the annihilation
operators `a_j` of `m` fermionic modes and their realifications `ã_j = Γ(a_j)`: the realified
creation operator is the transpose, `Γ(a_j†) = ã_jᵀ` (168), and the CAR hold over the reals,
`{ã_i, ã_j} = 0`, `{ã_iᵀ, ã_jᵀ} = 0`, `{ã_i, ã_jᵀ} = δ_ij 1_{2d_m}` (169). -/
theorem eq_168_169 (m : ℕ) :
    (∀ j, RealQT.stdMap (annihilation m j)ᴴ = (RealQT.stdMap (annihilation m j))ᵀ) ∧
      (∀ i j, RealQT.stdMap (annihilation m i) * RealQT.stdMap (annihilation m j) +
        RealQT.stdMap (annihilation m j) * RealQT.stdMap (annihilation m i) = 0) ∧
      (∀ i j, (RealQT.stdMap (annihilation m i))ᵀ * (RealQT.stdMap (annihilation m j))ᵀ +
        (RealQT.stdMap (annihilation m j))ᵀ * (RealQT.stdMap (annihilation m i))ᵀ = 0) ∧
      ∀ i j, RealQT.stdMap (annihilation m i) * (RealQT.stdMap (annihilation m j))ᵀ +
        (RealQT.stdMap (annihilation m j))ᵀ * RealQT.stdMap (annihilation m i) =
          if i = j then 1 else 0 := by sorry

end RealTsirelson
