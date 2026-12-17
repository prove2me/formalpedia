-- Prove2me | Theorems.hex_a4.hex_b9.Thm_ShadowIncapacity_eq_S92
-- name    : ShadowIncapacity.eq_S92
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:17.684807+00:00
-- url     : https://prove2.me/theorems/a4b9c9a4-ac0d-59b7-8dc9-8990b013c972
-- title:
--   Eq. (S92) — (ω^Λ)^{T_A} = (1 + 2F − 3Φ)/12, spectrum {1/4 ×5, 0, −1/12 ×3}; the Choi state is NPT
-- statement:
--   For the normalized Choi state $\omega^\Lambda_{AB}=(\mathrm{id}_A\otimes\Lambda_{A'\to B})(\Phi_{AA'})$, the partial transpose on $A$ is $(\omega^\Lambda_{AB})^{T_A}=\frac1{12}(1_{AB}+2F_{AB}-3\Phi_{AB})$, and its spectrum with multiplicities is $\{(1/4)^{\times5},0,(-1/12)^{\times3}\}$ (S92). In particular the Choi state is NPT: $(\omega^\Lambda)^{T_A}\not\succeq0$.
--
--   Differences from the source:
--   - encoding: the spectrum (eigenvalues with multiplicity) of the Hermitian 9 × 9 matrix (ω^Λ)^{T_A} → the multiset of roots of its characteristic polynomial over ℂ; reason: for a matrix over ℂ the roots of the characteristic polynomial, with multiplicity, are its eigenvalues with algebraic multiplicity, which equal the geometric ones for a Hermitian matrix
-- source:
--   arXiv:2607.24693v3, Eq. (S92) (NPT Choi state), p. S18, PDF 27

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Eq. (S92)** (NPT Choi state; arXiv:2607.24693v3, p. S18). The partial transpose on `A` of the
normalized Choi state `ω^Λ_{AB} = (id_A ⊗ Λ_{A'→B})(Φ_{AA'})` is
`(ω^Λ)^{T_A} = (1/12)(1_{AB} + 2F_{AB} − 3Φ_{AB})`, its spectrum (with multiplicity) is
`{(1/4)^{×5}, 0, (−1/12)^{×3}}`, and in particular the Choi state is NPT. -/
theorem eq_S92 :
    ptA choiStateΛ = (1 / 12 : ℂ) • (1 + (2 : ℂ) • swapOp (Fin 3) - (3 : ℂ) • maxEnt (Fin 3)) ∧
    (ptA choiStateΛ).charpoly.roots =
      Multiset.replicate 5 (1 / 4 : ℂ) + {0} + Multiset.replicate 3 (-1 / 12 : ℂ) ∧
    ¬ (ptA choiStateΛ).PosSemidef := by sorry

end ShadowIncapacity
