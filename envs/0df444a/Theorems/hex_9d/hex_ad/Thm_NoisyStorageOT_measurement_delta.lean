-- Prove2me | Theorems.hex_9d.hex_ad.Thm_NoisyStorageOT_measurement_delta
-- name    : NoisyStorageOT.measurement_delta
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:19.974455+00:00
-- url     : https://prove2.me/theorems/9dadb585-5844-5150-92d4-69ed9cdbcdf8
-- title:
--   Sec. I: every measurement has $\Delta(M)\le\tfrac12(1+2^{-1/2})$, with equality for the Breidbart measurement
-- statement:
--   For every POVM $\{M_k\}$ on a qubit with finitely many outcomes, acting as $M(\rho)=\sum_k\mathrm{Tr}(M_k\rho)|k\rangle\langle k|$,
--   $$\Delta(M)\le\tfrac12\big(1+2^{-1/2}\big),$$
--   and the measurement in the Breidbart basis $\{|0\rangle_B\langle0|_B,|1\rangle_B\langle1|_B\}$ attains $\Delta=\tfrac12(1+2^{-1/2})$.
--
--   Differences from the source:
--   - reading: $\Delta$ is introduced only through the inequality (4) → $\Delta(S)=\sqrt{P_g(X|S(\sigma_+))P_g(X|S(\sigma_\times))}$, the tight value; reason: the paper's maximization of $\Delta$ (Theorem 2), Lemma 3 and the values on pp. 3, 5 and 7 are about the tight value
--   - reading: "$\Delta(M)\equiv\tfrac12(1+2^{-1/2})$ which can be achieved by a measurement in the Breidbart basis" → $\Delta(M)\le\tfrac12(1+2^{-1/2})$ for every measurement, with equality for the Breidbart measurement; reason: a measurement in the computational basis has $\Delta=1/\sqrt2$, so $\equiv$ can only mean the best value over measurements, attained by the Breidbart measurement
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Sec. I, ∆ of a measurement (p. 3)

import Mathlib
import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84

/-!
# NoisyStorageOT.measurement_delta

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Sec. I, `Δ` of a measurement (p. 3).

"For example, when `S` is a quantum measurement `M` mapping the state `σ_{z,b}` onto purely
classical information it can be argued (e.g. by using a purification argument and Corollary 4.15
in [18]) that `Δ(M) ≡ ½(1 + 2^{−1/2})` which can be achieved by a measurement in the Breidbart
basis …"

Read as: `½(1 + 2^{−1/2})` is the best value of `Δ` over all measurements with finitely many
outcomes, and the Breidbart measurement attains it.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem measurement_delta :
    (∀ (K : Type) [Fintype K] [DecidableEq K] (M : K → Matrix (Fin 2) (Fin 2) ℂ),
      IsPOVM M → DeltaMap (measMap M) ≤ (1 / 2) * (1 + (2 : ℝ) ^ (-(1 / 2 : ℝ)))) ∧
    DeltaMap (measMap breidbartPOVM) = (1 / 2) * (1 + (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by sorry

end NoisyStorageOT
