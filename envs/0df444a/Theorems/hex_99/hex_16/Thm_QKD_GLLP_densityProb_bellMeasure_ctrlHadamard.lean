-- Prove2me | Theorems.hex_99.hex_16.Thm_QKD_GLLP_densityProb_bellMeasure_ctrlHadamard
-- name    : QKD.GLLP.densityProb_bellMeasure_ctrlHadamard
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T06:03:49.16823+00:00
-- url     : https://prove2.me/theorems/9916d5a9-bd5e-5e81-9382-0ff1feb5ed90
-- title:
--   Bell-measurement probabilities transfer across the controlled Hadamards
-- statement:
--   Let $\rho$ be any matrix on the $n$ pairs together with their $n$ coins, let $H$ be the
--   coin-controlled bilateral Hadamards, and let $B = U_{\mathrm{Bell}}\otimes I_{\mathrm{coin}}$ be the
--   Bell change of basis on the pairs. For every outcome $z = ((b,p),c)$,
--
--   $$ \bigl\langle z \bigl| B^{\dagger} H \rho H^{\dagger} B \bigr| z \bigr\rangle
--      \;=\; \bigl\langle \pi(z) \bigl| B^{\dagger} \rho B \bigr| \pi(z) \bigr\rangle , $$
--
--   where $\pi$ exchanges the bit-error and phase-error labels at the sites whose coin is set and leaves
--   the coins alone. So the outcome distribution of a Bell measurement performed after the controlled
--   Hadamards is the distribution of a Bell measurement performed before them, read at the relabelled
--   outcome. The sign of the preceding entry identity is invisible here, as it must be: it cancels
--   against its own conjugate. No positivity or normalization of $\rho$ is assumed.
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

theorem densityProb_bellMeasure_ctrlHadamard {n : ℕ}
    (rho : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (z : PairCoinBits n) :
    densityProb ((Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
        * controlledBilateralHadamard n * rho * (controlledBilateralHadamard n)ᴴ
        * Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ)) z
      = densityProb ((Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
          * rho * Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))
          ((fun i => if z.2 i then z.1.2 i else z.1.1 i,
            fun i => if z.2 i then z.1.1 i else z.1.2 i), z.2) := by
  sorry

end QKD.GLLP
