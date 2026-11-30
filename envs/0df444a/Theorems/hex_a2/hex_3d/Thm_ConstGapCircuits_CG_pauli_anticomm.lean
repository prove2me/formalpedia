-- Prove2me | Theorems.hex_a2.hex_3d.Thm_ConstGapCircuits_CG_pauli_anticomm
-- name    : ConstGapCircuits.CG.pauli_anticomm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:16:13.474135+00:00
-- url     : https://prove2.me/theorems/a23dfebf-cf32-50ba-a6df-1b742193ff0b
-- title:
--   Products of Pauli strings
-- statement:
--   For Pauli strings $P,Q$ on $n$ qubits (tensor products of $I,X,Y,Z$),
--
--   1. $P^2=1$ and $P$ is Hermitian;
--   2. $PQ=-QP$ if $P,Q$ anticommute in the combinatorial sense (an odd number of positions carry distinct non-identity letters), and $PQ=QP$ otherwise;
--   3. $PQ=i^k R$ for some $k\in\{0,1,2,3\}$, where $R$ is the letterwise phase-free product.
--
--   These are the standard facts on Pauli operators used throughout Section 3 of the source.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Section 3 (Pauli operators), eq. (2.37)

import Definitions.hex_f5.hex_55.Def_ConstGapCircuits_CG_pauliComb
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.pauli_anticomm {n : ℕ} (p q : Fin n → Fin 4) :
    (CG.anti p q → pauli p * pauli q = -(pauli q * pauli p)) ∧
    (¬ CG.anti p q → pauli p * pauli q = pauli q * pauli p) ∧
    pauli p * pauli p = 1 ∧ (pauli p).IsHermitian ∧
    ∃ k : Fin 4, pauli p * pauli q = (Complex.I ^ (k : ℕ)) • pauli (CG.pmul p q) := by sorry

end ConstGapCircuits
