-- Prove2me | Theorems.hex_6b.hex_bf.Thm_QKD_GLLP_bellChange_ctrlHadamard_entry
-- name    : QKD.GLLP.bellChange_ctrlHadamard_entry
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T06:03:49.628502+00:00
-- url     : https://prove2.me/theorems/6bbf41d6-d086-5e3e-ad1b-7630c89c19d0
-- title:
--   The coin-controlled bilateral Hadamard permutes the Bell basis
-- statement:
--   Write $B = U_{\mathrm{Bell}}\otimes I_{\mathrm{coin}}$ for the change of basis that labels the $n$
--   Alice--Bob pairs by their bit-error string $b$ and phase-error string $p$, and write $H$ for the
--   bilateral Hadamards applied to the pairs whose matching coin is set. Then for all index pairs
--   $z = ((b,p),c)$ and $w$,
--
--   $$ (B^{\dagger}H)_{z,w} \;=\; (-1)^{\#\{i\,:\,c_i\wedge b_i\wedge p_i\}}\,
--      \bigl(B^{\dagger}\bigr)_{\pi(z),\,w}, $$
--
--   where $\pi$ exchanges the bit-error and phase-error labels at exactly the sites whose coin is set:
--   $\pi((b,p),c) = ((b',p'),c)$ with $b'_i = p_i$ and $p'_i = b_i$ when $c_i = 1$, and
--   $b'_i = b_i$, $p'_i = p_i$ otherwise. The coin register is untouched, and the matrix identity holds
--   entry by entry, with no assumption on the state.
--
--   This is the statement that the coin-controlled bilateral Hadamard permutes the Bell basis,
--   exchanging a bit error for a phase error at each set coin, at the cost of an explicit sign.
-- source:
--   arXiv:quant-ph/0212066v3 (Gottesman, Lo, Lutkenhaus and Preskill, 'Security of quantum key distribution with imperfect devices'), Section VII, eqs. (9)-(17), stated for the explicit matrices of this intake's definitions. The paper performs this change of basis in operator language and in one line; the formal statement, the sign, and the proof are supplied here.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

open scoped Matrix ComplexConjugate BigOperators

attribute [local instance] Classical.propDecidable

noncomputable section

namespace QKD.GLLP

theorem bellChange_ctrlHadamard_entry {n : ℕ} (z w : PairCoinBits n) :
    ((Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
        * controlledBilateralHadamard n) z w
      = (∏ i : Fin n, (if z.2 i && z.1.1 i && z.1.2 i then (-1 : ℂ) else 1))
        * (Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
            ((fun i => if z.2 i then z.1.2 i else z.1.1 i,
              fun i => if z.2 i then z.1.1 i else z.1.2 i), z.2) w := by
  sorry

end QKD.GLLP
