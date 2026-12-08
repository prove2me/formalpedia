-- Prove2me | Theorems.hex_d1.hex_3a.Thm_FermionicQC_eq_13_14
-- name    : FermionicQC.eq_13_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:59:51.620103+00:00
-- url     : https://prove2.me/theorems/d13aaefe-64ab-5658-bc7b-a5d0832e796b
-- title:
--   Sec. 4, Eqs. (13)-(14) (p. 8) — Eqs. (13)-(14): fermionic forms of Λ(e^{iπ/4}), Λ(σᶻ), H̃ and G̃ (corrected: G = 2^{-1/2}(1 i; i 1))
-- statement:
--   $\Lambda(e^{i\pi/4})=\exp(\tfrac{i\pi}4a_0^\dagger a_0)$ on one LFM and $\Lambda(\sigma^z)=\exp(i\pi a_0^\dagger a_0a_1^\dagger a_1)$ on two (13); $\tilde H[0,1]=\Lambda(-i)[1]\,\tilde G[0,1]\,\Lambda(-i)[1]$ with $G=2^{-1/2}\begin{pmatrix}1&i\\ i&1\end{pmatrix}$; and $\tilde G=\exp\big(-\tfrac{i\pi}4(a_0-a_0^\dagger)(a_1+a_1^\dagger)\big)=\exp\big(\tfrac{i\pi}4(a_0^\dagger a_1+a_1^\dagger a_0)\big)\exp\big(\tfrac{i\pi}4(a_1a_0+a_0^\dagger a_1^\dagger)\big)$ (14). All equalities are exact (no phase).
--
--   Differences from the source:
--   - correction: G = (1 i; i 1) → G = 2^{-1/2} (1 i; i 1); reason: typo: the printed G is √2 times a unitary, so G̃ would be √2 times a unitary, while exp(−iπ/4 (a_0 − a_0†)(a_1 + a_1†)) is unitary and H̃ = Λ(−i)G̃Λ(−i) would fail by the factor √2; with 2^{-1/2} both identities hold exactly (checked numerically; DISPROOF.md)
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 4, Eqs. (13)-(14) (p. 8)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 4, Eqs. (13)-(14) (p. 8).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 4, Eqs. (13)-(14)** (p. 8). `Λ(e^{iπ/4}) = exp(iπ/4 a_0†a_0)`, `Λ(σ^z) = exp(iπ a_0†a_0a_1†a_1)` (13);
`H̃[0,1] = Λ(-i)[1] G̃[0,1] Λ(-i)[1]` with `G = 2^{-1/2}(1 i; i 1)`; and
`G̃ = exp(-iπ/4 (a_0 - a_0†)(a_1 + a_1†)) = exp(iπ/4 (a_0†a_1 + a_1†a_0)) exp(iπ/4 (a_1a_0 + a_0†a_1†))` (14). -/
theorem eq_13_14 :
    phaseCtrl (Complex.exp (Complex.I * (Real.pi / 4 : ℝ))) =
      NormedSpace.exp ((Complex.I * (Real.pi / 4 : ℝ)) • (create 1 0 * annihilate 1 0)) ∧
    cz = NormedSpace.exp ((Complex.I * (Real.pi : ℝ)) •
      (create 2 0 * annihilate 2 0 * create 2 1 * annihilate 2 1)) ∧
    hTilde = qubitApply (phaseCtrl (-Complex.I)) ![(1 : Fin 2)] * gTilde *
      qubitApply (phaseCtrl (-Complex.I)) ![(1 : Fin 2)] ∧
    gTilde = NormedSpace.exp ((-(Complex.I * (Real.pi / 4 : ℝ))) •
      ((annihilate 2 0 - create 2 0) * (annihilate 2 1 + create 2 1))) ∧
    gTilde = NormedSpace.exp ((Complex.I * (Real.pi / 4 : ℝ)) •
        (create 2 0 * annihilate 2 1 + create 2 1 * annihilate 2 0)) *
      NormedSpace.exp ((Complex.I * (Real.pi / 4 : ℝ)) •
        (annihilate 2 1 * annihilate 2 0 + create 2 0 * create 2 1)) := by sorry

end FermionicQC
