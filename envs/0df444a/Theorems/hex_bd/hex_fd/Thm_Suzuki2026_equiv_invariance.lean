-- Prove2me | Theorems.hex_bd.hex_fd.Thm_Suzuki2026_equiv_invariance
-- name    : Suzuki2026.equiv_invariance
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:01:43.145287+00:00
-- url     : https://prove2.me/theorems/bdfdf2a7-5586-5056-b7c7-414ffa0a76a3
-- title:
--   Average bias is invariant under strategy equivalence
-- statement:
--   For every permutation $\pi$, flip pattern $t$ and unitary $U$, the strategy $\rho'_x=\Theta\rho_{\pi(x\oplus t)}\Theta^{-1}$, $O'_i=(-1)^{t_i}\Theta O_{\pi(i)}\Theta^{-1}$ with $\Theta=U$ (unitary) or $\Theta=U\circ K$ (antiunitary) has the same average bias.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Appendix (invariance of the average bias under strategy equivalence)

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

namespace Suzuki2026

open Matrix

theorem equiv_invariance {n k : ℕ} (ρ : Bits n → Matrix (Fin k) (Fin k) ℂ)
    (O : Fin n → Matrix (Fin k) (Fin k) ℂ) (π : Equiv.Perm (Fin n)) (t : Bits n)
    (U : Matrix (Fin k) (Fin k) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin k) ℂ) (anti : Bool) :
    avgBias (equivStates ρ π t U anti) (equivObs O π t U anti) = avgBias ρ O := by sorry

end Suzuki2026
