-- Prove2me | Theorems.hex_ab.hex_7b.Thm_ShadowIncapacity_proposition_S23
-- name    : ShadowIncapacity.proposition_S23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:32.797484+00:00
-- url     : https://prove2.me/theorems/ab7bd09d-4725-5b74-9630-bbb5294749d8
-- title:
--   Proposition S23 — M_H has private information 1 − h₂(2 − √2) = 0.021339915649840… > 0
-- statement:
--   For the equiprobable ensemble $\rho_x=|x\rangle\langle x|_A\otimes\frac12 1_{A'}$, $x\in\{0,1\}$ (S154), the channel $M_H$ satisfies $I(X;BB')-I(X;E_H)=1-h_2(2-\sqrt2)=0.021339915649840\ldots>0$ (S155), where $E_H$ is the output of a complementary channel.
--
--   Differences from the source:
--   - encoding: S(E)_ω, I(U;E)_ω computed with the isometric extension V → S(E) computed as S(RB) of (id_R ⊗ N)(ψ_RA) for the canonical purification ψ_RA; reason: ω_RBE is pure, so S(E) = S(RB) for every V; same values
--   - encoding: the printed truncated decimal 0.021339915649840… → 0.021339915649840 ≤ 1 − h₂(2 − √2) < 0.021339915649841; reason: a truncated decimal expansion states exactly this interval
-- source:
--   arXiv:2607.24693v3, Proposition S23, p. S27, PDF 36

import Mathlib
import Definitions.hex_3e.hex_f3.Def_ShadowIncapacity_Entropy
import Definitions.hex_82.hex_32.Def_ShadowIncapacity_PPTPartner
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Proposition S23** (Positive private information; arXiv:2607.24693v3, p. S27). For the
equiprobable input ensemble `ρ_x = |x⟩⟨x|_A ⊗ ½ 1_{A'}`, `x ∈ {0, 1}` (S154), the channel `M_H`
satisfies `I(X; BB') − I(X; E_H) = 1 − h₂(2 − √2) = 0.021339915649840… > 0` (S155), where `E_H` is the
output of a complementary channel. -/
theorem proposition_S23 :
    privInfo MH (fun _ : Fin 2 => (1 / 2 : ℝ)) ensH = 1 - WildeQIT.binaryEntropy (2 - Real.sqrt 2) ∧
    (0.021339915649840 : ℝ) ≤ 1 - WildeQIT.binaryEntropy (2 - Real.sqrt 2) ∧
    1 - WildeQIT.binaryEntropy (2 - Real.sqrt 2) < (0.021339915649841 : ℝ) ∧
    0 < 1 - WildeQIT.binaryEntropy (2 - Real.sqrt 2) := by sorry

end ShadowIncapacity
