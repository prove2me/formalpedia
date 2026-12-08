-- Prove2me | Theorems.hex_7b.hex_f7.Thm_LocalInfoDeficit_separable_nonlocal_example
-- name    : LocalInfoDeficit.separable_nonlocal_example
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:54.932488+00:00
-- url     : https://prove2.me/theorems/7bf755a5-7153-59cd-9ff7-cb2bb75fdb9d
-- title:
--   Eq. (50) — a separable two-qubit state with distinguishable eigenkets and $\Delta=3/2-\tfrac34\log_23>0$ (corrected: printed $\Delta=.1887$ is $I_l$)
-- statement:
--   Let $\rho=\tfrac14|00\rangle\langle00|+\tfrac14|11\rangle\langle11|+\tfrac12|\psi^-\rangle\langle\psi^-|$ with $\psi^-=(|01\rangle-|10\rangle)/\sqrt2$, one qubit per party. Then:
--
--   1. $\rho$ is separable.
--   2. Its eigenkets $|00\rangle,|11\rangle,|\psi^-\rangle$ are orthonormal and perfectly distinguishable by measuring both qubits in the computational basis, since no computational basis string occurs in two of them.
--   3. $I(\rho)=1/2$, $I_l(\rho)=\tfrac34\log_23-1\approx0.1887$ and $\Delta(\rho)=\tfrac32-\tfrac34\log_23\approx0.3113>0$.
--
--   Hence there exist separable states that are informationally nonlocal, $\Delta(\rho_{\rm separable})>0$ (eq. (48)).
--
--   Differences from the source:
--   - correction: ∆ = .1887 → ∆ = 3/2 − (3/4) log₂ 3 ≈ 0.3113 (and I_l = (3/4) log₂ 3 − 1 ≈ 0.1887 as printed); reason: with the printed I = 1/2 and I_l = 3/4 log 3 − 1 ≈ 0.1887, Definition 4 gives ∆ = I − I_l ≈ 0.3113; .1887 is the value of I_l. Confirmed by eq. (65) with p = (1/4, 1/4, 0, 1/2) and by a numerical one-way optimization (0.311278)
--   - correction: ψ− as printed in eq. (16), (|00⟩ − |11⟩)/√2 → ψ− = (|01⟩ − |10⟩)/√2 (Section IX); reason: (16)'s vector is not orthogonal to |00⟩, contradicting 'eigenkets |00⟩, |11⟩, |ψ−⟩'; Section IX defines ψ± = (|01⟩ ± |10⟩)/√2
--   - reading: 'perfectly distinguishable under LOCC, since Alice and Bob just need to measure in the computation basis and compare results' → the eigenkets are orthonormal and no computational basis string has a nonzero amplitude in two of them; reason: this is the property the sentence gives as the reason
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Section VII A, eq. (50), p. 18

import Mathlib
import Definitions.hex_b1.hex_a4.Def_LocalInfoDeficit_Deficit
import Definitions.hex_8c.hex_e3.Def_LocalInfoDeficit_Separable
import Definitions.hex_c6.hex_2f.Def_LocalInfoDeficit_Bell

open Matrix

namespace LocalInfoDeficit

/-- **Non-locality without entanglement and with distinguishability** (arXiv:quant-ph/0410090v1, Section VII A,
eq. (50), p. 18, and eq. (48)). The two-qubit state
`ρ = ¼|00⟩⟨00| + ¼|11⟩⟨11| + ½|ψ−⟩⟨ψ−|` (50), `ψ− = (|01⟩ − |10⟩)/√2`, one qubit per party, is
(a) separable; (b) its eigenkets `|00⟩, |11⟩, |ψ−⟩` are orthonormal and perfectly distinguishable by
measuring both qubits in the computational basis (no computational basis string appears in two of
them); (c) `I = 1/2`, `Il = (3/4) log₂ 3 − 1` and `∆ = 3/2 − (3/4) log₂ 3 > 0`. Hence a separable
state with `∆ > 0` exists (48). -/
theorem separable_nonlocal_example :
    IsSep (d := qubitDim) (fun a : Fin 2 => a) (toTQ rho50) ∧
    ((∀ k k' : Fin 3, ∑ x, star (ket50 k x) * ket50 k' x = if k = k' then 1 else 0) ∧
      (∀ (x : Fin 2 × Fin 2) (k k' : Fin 3), k ≠ k' → ket50 k x = 0 ∨ ket50 k' x = 0)) ∧
    information (toTQ rho50) = 1 / 2 ∧
    localisable (d := qubitDim) (fun a : Fin 2 => a) (toTQ rho50) = 3 / 4 * Real.logb 2 3 - 1 ∧
    deficit (d := qubitDim) (fun a : Fin 2 => a) (toTQ rho50) = 3 / 2 - 3 / 4 * Real.logb 2 3 ∧
    0 < deficit (d := qubitDim) (fun a : Fin 2 => a) (toTQ rho50) := by sorry

end LocalInfoDeficit
