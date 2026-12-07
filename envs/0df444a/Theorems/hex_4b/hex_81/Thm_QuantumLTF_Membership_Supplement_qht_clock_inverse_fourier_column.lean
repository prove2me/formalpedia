-- Prove2me | Theorems.hex_4b.hex_81.Thm_QuantumLTF_Membership_Supplement_qht_clock_inverse_fourier_column
-- name    : QuantumLTF.Membership.Supplement.qht_clock_inverse_fourier_column
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T18:46:30.182229+00:00
-- url     : https://prove2.me/theorems/4b816965-fbb5-5a95-9a8c-3b4f2cb160e3
-- title:
--   Controlled phase clock is an exact inverse Fourier column
-- statement:
--   Let $q$ be the clock width and $0\\le k<2^q$ the Hermite degree. Apply the negative phase for $k$ at each bit weight of a uniform $q$-qubit superposition. The resulting clock is the inverse Fourier column indexed by the most-significant-bit representation of $k$. The identity fixes the exact phase and register convention used for degree readout.
-- source:
--   Exact endpoints of Hermite phase estimation for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_4f.hex_db.Def_Section5Verified_Section5QuadraticPhase
import Definitions.hex_e3.hex_a1.Def_QAlgorithms_Defs_Fourier
open QAlgorithms

theorem QuantumLTF.Membership.Supplement.qht_clock_inverse_fourier_column
    (q k : ℕ) (hk : k < 2^q) (y : Qubits q) :
    (star (qftQubits q)) y (natToBits q k) =
      (∏ j : Fin q, section5_phase
        (if y j then -2*Real.pi*(k:ℝ)*(2:ℝ)^(q-1-j.val)/(2:ℝ)^q else 0)) /
        (Real.sqrt ((2:ℝ)^q) : ℂ) := by sorry
