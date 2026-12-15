-- Prove2me | Theorems.hex_8b.hex_62.Thm_QKD_GLLP_phaseBitGapFailure_le_coin_deviations
-- name    : QKD.GLLP.phaseBitGapFailure_le_coin_deviations
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T06:13:06.286306+00:00
-- url     : https://prove2.me/theorems/8b62320c-c7be-5ada-8c9a-6258cd2567d7
-- title:
--   The phase-bit gap failure is bounded by two coin-weight deviations
-- statement:
--   Let $\rho$ be a normalized joint state of $n$ Alice--Bob pairs and their $n$ virtual basis coins,
--   and let $\varepsilon > 0$. Write $B = U_{\mathrm{Bell}}\otimes I_{\mathrm{coin}}$ for the Bell change
--   of basis on the pairs. Then the probability that a Bell measurement made after the coin-controlled
--   bilateral Hadamards finds a phase-error fraction and a bit-error fraction differing by at least
--   $2(f(\Delta)+\varepsilon)$ is at most
--
--   $$ \Pr\bigl[\,|n/2 - |b \oplus c|\,| \geq n(f(\Delta)+\varepsilon)\bigr]
--     \; + \; \Pr\bigl[\,|n/2 - |p \oplus c|\,| \geq n(f(\Delta)+\varepsilon)\bigr], $$
--
--   both probabilities taken in the state $B^{\dagger}\rho B$, where $b$, $p$ and $c$ are the
--   bit-error, phase-error and coin strings of the measurement outcome.
--
--   So the two-sided gap estimate of arXiv:quant-ph/0212066v3, Lemma 2 follows from two one-sided
--   coin-weight concentration estimates, each of the form that the paper's Lemma 1 delivers, applied to
--   the two registers obtained by exclusive-oring an error string into the coin. No concentration input
--   is used here: the statement is the reduction itself, valid for every state and every $\varepsilon$,
--   and it is where the factor $2$ in the conclusion of Lemma 2 comes from.
-- source:
--   arXiv:quant-ph/0212066v3 (Gottesman, Lo, Lutkenhaus and Preskill), Section VII, the reduction of Lemma 2 to its eqs. (15) and (23), stated for the explicit matrices of this intake's definitions. The paper's one-line argument 'since ngap = nZgap + nXgap' is the content; the counting identity behind it, the union bound, and the proof are supplied here.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

open scoped Matrix ComplexConjugate BigOperators

attribute [local instance] Classical.propDecidable

noncomputable section

namespace QKD.GLLP

theorem phaseBitGapFailure_le_coin_deviations {n : ℕ}
    (rho : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (hrho : IsDensityMatrix rho)
    (delta epsilon : ℝ) :
    phaseBitGapFailure rho delta epsilon
      ≤ densityEvent ((Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
            * rho * Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))
          (fun z => (n : ℝ) * (entropyGap delta + epsilon)
            ≤ |(n : ℝ) / 2 - (hammingWeight (fun i => Bool.xor (z.1.1 i) (z.2 i)) : ℝ)|)
        + densityEvent ((Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ
            * rho * Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))
          (fun z => (n : ℝ) * (entropyGap delta + epsilon)
            ≤ |(n : ℝ) / 2 - (hammingWeight (fun i => Bool.xor (z.1.2 i) (z.2 i)) : ℝ)|) := by
  sorry

end QKD.GLLP
