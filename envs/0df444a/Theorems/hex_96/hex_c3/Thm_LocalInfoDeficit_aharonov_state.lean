-- Prove2me | Theorems.hex_96.hex_c3.Thm_LocalInfoDeficit_aharonov_state
-- name    : LocalInfoDeficit.aharonov_state
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:55.637486+00:00
-- url     : https://prove2.me/theorems/96c3dab2-6d5c-55bc-98eb-beb4980cdcae
-- title:
--   Section VIII C — Aharonov state: $I=N\log_2N$, $I_l/N^N\to0$, and $I_l=1$, $\Delta/N=\log_2N-1/N$ only at $N=2$ (corrected: printed $I_l=1$ for every $N$ is false for $N\ge3$)
-- statement:
--   For $N\ge2$ parties, each holding one $N$-dimensional subsystem of the Aharonov state $\psi^N_A$ (eq. (59)):
--
--   1. the total information is $I(\psi^N_A)=N\log_2N$;
--   2. at $N=2$ (the singlet) the localisable information is $I_l(\psi^2_A)=1$ and $\Delta(\psi^2_A)/2=\log_2 2-1/2$;
--   3. for every $N\ge3$, $I_l(\psi^N_A)\ne1$ and $\Delta(\psi^N_A)/N\ne\log_2N-1/N$: the printed claim "$I_l=1$ regardless of how large $N$ is" (and with it $\Delta/N=\log N-1/N$) is false there;
--   4. the localisable information per dimension goes to zero, $I_l(\psi^N_A)/N^N\to0$.
--
--   The reason for clause 3: every party dephases its qudit in the computational basis and sends it to one party, which leaves the uniform mixture of the $N!$ permutation strings there, so $I_l(\psi^N_A)\ge N\log_2N-\log_2N!>1$ for $N\ge3$ (`LocalInfoDeficit.aharonov_state_false`; DISPROOF.md).
--
--   Differences from the source:
--   - correction: I_l(ψ_N) = 1 and ∆(ψ_N)/N = log N − 1/N for every N → these values at N = 2, and their negation for every N ≥ 3; reason: counterexample: the computational-basis collect-everything protocol is CLOCC and gives I_l(ψ_N) ≥ N log₂ N − log₂ N!, which is > 1 for every N ≥ 3 (≈ 2.17 at N = 3); at N = 2 the state is the singlet, with I_l = 1. Only the refuted cases are changed
--   - reading: 'the amount of localisable information per dimension goes very fast to zero as N^−N' → I_l(ψ_N)/N^N → 0 as N → ∞; reason: the dimension of the total space is N^N, and the rate N^−N rests on the refuted value I_l = 1
--   - encoding: |a_1 … a_N⟩ with the permutation symbol ε → party j holds the digit π(j) of the basis string of the permutation π; reason: the standard reading of (59)
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Section VIII C, Aharonov state, pp. 20-21

import Mathlib
import Definitions.hex_b1.hex_a4.Def_LocalInfoDeficit_Deficit
import Definitions.hex_43.hex_be.Def_LocalInfoDeficit_Aharonov

open Matrix Filter Topology

namespace LocalInfoDeficit

/-- **The Aharonov state** (arXiv:quant-ph/0410090v1, Section VIII C, pp. 20-21), with the printed
value of `Il` corrected. For `N ≥ 2` parties, each holding one `N`-dimensional subsystem of the
Aharonov state `ψ_N` (59):

* the total information is `I(ψ_N) = N log₂ N` (as printed);
* the printed values "`Il = 1` regardless of how large `N` is" and `∆(ψ_N)/N = log₂ N − 1/N` hold
  at `N = 2` (the singlet) and fail for every `N ≥ 3` (the printed claim is false there:
  dephasing every qudit in the computational basis and collecting them at one party already gives
  `Il(ψ_N) ≥ N log₂ N − log₂ N! > 1`; see `LocalInfoDeficit.aharonov_state_false`);
* the localisable information per dimension goes to zero, `Il(ψ_N)/N^N → 0` (as printed). -/
theorem aharonov_state :
    (∀ N : ℕ, 2 ≤ N → information (aharonovState N) = N * Real.logb 2 N) ∧
    (localisable (fun j : Fin 2 => j) (aharonovState 2) = 1 ∧
      deficit (fun j : Fin 2 => j) (aharonovState 2) / 2 = Real.logb 2 2 - 1 / 2) ∧
    (∀ N : ℕ, 3 ≤ N →
      localisable (fun j : Fin N => j) (aharonovState N) ≠ 1 ∧
      deficit (fun j : Fin N => j) (aharonovState N) / N ≠ Real.logb 2 N - 1 / N) ∧
    Tendsto (fun N : ℕ => localisable (fun j : Fin N => j) (aharonovState N) / (N : ℝ) ^ N)
      atTop (𝓝 0) := by sorry

end LocalInfoDeficit
