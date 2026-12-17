-- Prove2me | Theorems.hex_99.hex_d2.Thm_SharpQCap_eq_56
-- name    : SharpQCap.eq_56
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:55.866515+00:00
-- url     : https://prove2.me/theorems/99d235c8-46e7-5e90-91bb-c4e895325b9f
-- title:
--   Eq. (56) — $\sum_kL_k^\dagger L_k=I$, $\Omega[\eta]^c=\mathcal D_\eta\circ\Omega[\eta]$, and $\Omega[\eta]$ is degradable for $0\le\eta\le1/2$
-- statement:
--   Let $d\ge3$, $0\le\eta\le1/2$, $\gamma=\eta/(1-\eta)$, and $L_0=|0\rangle_E\langle0|_B+\sqrt\gamma|1\rangle_E\langle1|_B$, $L_1=\sqrt{1-\gamma}|0\rangle_E\langle1|_B$, $L_k=|0\rangle_E\langle k|_B$ ($k=2,\dots,d-1$). Then $\sum_kL_k^\dagger L_k=I_B$, the complementary channel of $V_\eta=K_0\otimes|0\rangle_E+K_1\otimes|1\rangle_E$ satisfies $\Omega[\eta]^c(X)=\sum_kL_k\,\Omega[\eta](X)L_k^\dagger$ for every $X$, and hence $\Omega[\eta]$ is degradable.
--
--   Differences from the source: none.
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Eq. (56) (degradability of Ω[η] for η ≤ 1/2), p. 9

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_21.hex_38.Def_SharpQCap_Examples

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Eq. (56), p. 9:
"Use the Stinespring isometry `V_η = K₀^{[η]} ⊗ |0⟩_E + K₁^{[η]} ⊗ |1⟩_E`. For `0 ≤ η ≤ 1/2`, put
`γ = η/(1 − η)` and define a channel `D_η : B → E` by the Kraus operators
`L₀ := |0⟩_E⟨0|_B + √γ |1⟩_E⟨1|_B`, `L₁ := √(1 − γ) |0⟩_E⟨1|_B`, `L_k := |0⟩_E⟨k|_B`,
`k = 2, …, d − 1` (56). They satisfy `∑_k L_k† L_k = I_B`, and direct substitution gives
`Ω[η]^c = D_η ∘ Ω[η]`. Thus `Ω[η]` is degradable for every `0 ≤ η ≤ 1/2`."

`compl (omega d η _ _)` is the complement of `V_η` (environment `E = Fin 2`, Kraus order
`(K₀, K₁)`).
-/

open Matrix

namespace SharpQCap

/-- **Eq. (56)**: the Kraus family `L` is complete, it degrades `Ω[η]`, and `Ω[η]` is degradable,
for `0 ≤ η ≤ 1/2`. -/
theorem eq_56 (d : ℕ) (hd : 3 ≤ d) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    (∑ k, (omegaDegraderKraus d η k)ᴴ * omegaDegraderKraus d η k = 1) ∧
    (∀ X : Matrix (Fin d) (Fin d) ℂ, compl (omega d η h0 (by linarith)) X =
      ∑ k, omegaDegraderKraus d η k * (omega d η h0 (by linarith)).apply X *
        (omegaDegraderKraus d η k)ᴴ) ∧
    IsDegradable (omega d η h0 (by linarith)) := by sorry

end SharpQCap
