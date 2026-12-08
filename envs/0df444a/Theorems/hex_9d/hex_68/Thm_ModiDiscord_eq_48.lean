-- Prove2me | Theorems.hex_9d.hex_68.Thm_ModiDiscord_eq_48
-- name    : ModiDiscord.eq_48
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:57.330271+00:00
-- url     : https://prove2.me/theorems/9d687f16-4565-5230-a2d5-dbfb48923d8f
-- title:
--   Sec. II.J.1, Eq. (48) — a separable state with $D(B|A)>0$ and zero discord for measurements on $B$
-- statement:
--   The state $\rho_{AB}=\frac14\big(|00\rangle\langle00|+|11\rangle\langle11|+2|+\rangle\langle+|\otimes\frac{\mathbb 1}2\big)$ (Eq. (48)) is a separable density matrix with $\rho_A=\frac12(|+\rangle\langle+|+\frac12\mathbb 1)$ and $\rho_B=\frac12\mathbb 1$; its discord $D(B|A)$ for a measurement on $A$ is positive, and its discord for a measurement on $B$ is zero.
--
--   Differences from the source: none.
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. II.J.1, Eq. (48), p. 15

import Definitions.hex_0f.hex_3f.Def_ModiDiscord_Examples

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **A separable state that is not classical, Eq. (48)** (Modi et al., arXiv:1112.6238v3,
Sec. II.J.1, p. 15). `ρ_AB = ¼ (|00⟩⟨00| + |11⟩⟨11| + 2 |+⟩⟨+| ⊗ 𝟙/2)` is a separable state with
`ρ_A = ½ (|+⟩⟨+| + ½ 𝟙)` and `ρ_B = ½ 𝟙`; its discord for a measurement on `A` is positive and its
discord for a measurement on `B` is zero. -/
theorem eq_48 :
    QAlgorithms.IsDensityMatrix eq48State ∧ MadhokDiscord.IsSeparable eq48State ∧
    QAlgorithms.traceRight eq48State =
      (1 / 2 : ℂ) • (Matrix.vecMulVec plusKet (star plusKet) +
        (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    QAlgorithms.traceLeft eq48State = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    0 < discord eq48State ∧ MadhokDiscord.discord eq48State = 0 := by sorry

end ModiDiscord
