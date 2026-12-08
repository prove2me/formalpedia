-- Prove2me | Theorems.hex_d2.hex_97.Thm_FermionicQC_majorana_gate_identities
-- name    : FermionicQC.majorana_gate_identities
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:35.160987+00:00
-- url     : https://prove2.me/theorems/d2972edf-1f1a-5d5a-8740-04e36570bc14
-- title:
--   Sec. 6, Majorana forms of the gates (p. 12) — Majorana forms of a†a and of the gates (13)-(14)
-- statement:
--   On two LFMs, with $c_0=a_0+a_0^\dagger$, $c_1=-i(a_0-a_0^\dagger)$, $c_2=a_1+a_1^\dagger$, $c_3=-i(a_1-a_1^\dagger)$: $a_0^\dagger a_0=\tfrac12(1+ic_0c_1)$, $a_1^\dagger a_1=\tfrac12(1+ic_2c_3)$, $\exp(\tfrac{i\pi}4a_0^\dagger a_0)=e^{i\pi/8}\exp(-\tfrac\pi8c_0c_1)$, $\exp(-\tfrac{i\pi}4(a_0-a_0^\dagger)(a_1+a_1^\dagger))=\exp(\tfrac\pi4c_1c_2)$, $\exp(i\pi a_0^\dagger a_0a_1^\dagger a_1)=e^{-i\pi/4}\exp(\tfrac\pi4c_0c_1)\exp(\tfrac\pi4c_2c_3)\exp(\tfrac{i\pi}4c_0c_1c_2c_3)$.
--
--   Differences from the source:
--   - encoding: exp(iπ/4 a_0†a_0) as a gate on one LFM (Eq. (13)) → the same exponential on two LFMs (Fock space of modes 0, 1); reason: the p. 12 identities are written with c_0, …, c_3, i.e. on two LFMs
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 6, Majorana forms of the gates (p. 12)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 6, Majorana forms of the gates (p. 12).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 6, Majorana forms of the gates** (p. 12). With `c_0 = a_0 + a_0†`, `c_1 = -i(a_0 - a_0†)`,
`c_2 = a_1 + a_1†`, `c_3 = -i(a_1 - a_1†)` on two LFMs: `a_0†a_0 = ½(1 + i c_0c_1)`, `a_1†a_1 = ½(1 + i c_2c_3)`,
`exp(iπ/4 a_0†a_0) = e^{iπ/8} exp(-π/8 c_0c_1)`, `exp(-iπ/4 (a_0 - a_0†)(a_1 + a_1†)) = exp(π/4 c_1c_2)`,
`exp(iπ a_0†a_0a_1†a_1) = e^{-iπ/4} exp(π/4 c_0c_1) exp(π/4 c_2c_3) exp(iπ/4 c_0c_1c_2c_3)`. -/
theorem majorana_gate_identities :
    create 2 0 * annihilate 2 0 = (1 / 2 : ℂ) • (1 + Complex.I • (cAt 2 0 * cAt 2 1)) ∧
    create 2 1 * annihilate 2 1 = (1 / 2 : ℂ) • (1 + Complex.I • (cAt 2 2 * cAt 2 3)) ∧
    NormedSpace.exp ((Complex.I * (Real.pi / 4 : ℝ)) • (create 2 0 * annihilate 2 0)) =
      Complex.exp (Complex.I * (Real.pi / 8 : ℝ)) • NormedSpace.exp (((-Real.pi / 8 : ℝ) : ℂ) • (cAt 2 0 * cAt 2 1)) ∧
    NormedSpace.exp ((-(Complex.I * (Real.pi / 4 : ℝ))) •
        ((annihilate 2 0 - create 2 0) * (annihilate 2 1 + create 2 1))) =
      NormedSpace.exp (((Real.pi / 4 : ℝ) : ℂ) • (cAt 2 1 * cAt 2 2)) ∧
    NormedSpace.exp ((Complex.I * (Real.pi : ℝ)) • (create 2 0 * annihilate 2 0 * create 2 1 * annihilate 2 1)) =
      Complex.exp (-(Complex.I * (Real.pi / 4 : ℝ))) •
        (NormedSpace.exp (((Real.pi / 4 : ℝ) : ℂ) • (cAt 2 0 * cAt 2 1)) *
          NormedSpace.exp (((Real.pi / 4 : ℝ) : ℂ) • (cAt 2 2 * cAt 2 3)) *
          NormedSpace.exp ((Complex.I * (Real.pi / 4 : ℝ)) • (cAt 2 0 * cAt 2 1 * cAt 2 2 * cAt 2 3))) := by sorry

end FermionicQC
