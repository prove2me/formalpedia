-- Prove2me | Theorems.hex_56.hex_f9.Thm_QStateSearch_QS4_fid_test
-- name    : QStateSearch.QS4.fid_test
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:47:12.752494+00:00
-- url     : https://prove2.me/theorems/56f9f714-02a9-5841-9d24-c5826629ac57
-- title:
--   Fidelity is a distinguishing advantage after one extra query
-- statement:
--   For every classical-message verifier $V$ there is a classical-message verifier $V'$ on the same register with one more query slot and the same prover communication, such that for every deterministic prover $P$ and every unit vector $\psi$,
--
--   $$\mathrm{Acc}_{R_\psi}(V',P)=\langle\psi|\rho_{\mathrm{out}}|\psi\rangle,\qquad \mathrm{Acc}_{I}(V',P)=0,$$
--
--   where $\langle\psi|\rho_{\mathrm{out}}|\psi\rangle$ is the average fidelity of the output of $V$ (its oracle-input register at the end of the run with all queries $R_\psi$) with $|\psi\rangle$.
--
--   $V'$ runs $V$, resets the control qubit by a two-outcome verifier message, and then performs the Hadamard test: a Hadamard on the control, a controlled oracle query, and a second Hadamard, accepting on control $1$. This converts the fidelity statement (Theorem 1) into the distinguishing statement of Theorem 4 with $q+1$ queries.
--
--   **Formalization Note.** The fidelity is `fid V P ψ`; numbers of queries and prover bits are `numQueries` and `proverBits`.
-- source:
--   Barhoush, Quantum State Search with Classical Interactive Advice, arXiv:2610.25657 (STOC 2027 submission #1334), Theorem 1, p.2, and the Hadamard test in the proof of Theorem 5, p.15.

import Mathlib
import Definitions.hex_17.hex_21.Def_QStateSearch_Verifier
import Definitions.hex_65.hex_55.Def_QStateSearch_numQueries
import Definitions.hex_df.hex_36.Def_QStateSearch_proverBits
import Definitions.hex_f1.hex_4f.Def_QStateSearch_AccW
import Definitions.hex_93.hex_d1.Def_QStateSearch_refl
import Definitions.hex_9a.hex_47.Def_QStateSearch_fid
open Matrix

namespace QStateSearch.QS4

theorem fid_test {D : ℕ} {W : Type} [Fintype W] [DecidableEq W] (V : Verifier D W) :
    ∃ V' : Verifier D W, numQueries V' = numQueries V + 1 ∧ proverBits V' = proverBits V ∧
      ∀ (P : Prover) (ψ : EuclideanSpace ℂ (Fin D)), ‖ψ‖ = 1 →
        AccW V' (refl ψ) P = fid V P ψ ∧ AccW V' 1 P = 0 := by sorry

end QStateSearch.QS4
