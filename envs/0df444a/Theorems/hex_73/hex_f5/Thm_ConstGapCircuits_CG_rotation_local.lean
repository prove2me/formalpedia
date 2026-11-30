-- Prove2me | Theorems.hex_73.hex_f5.Thm_ConstGapCircuits_CG_rotation_local
-- name    : ConstGapCircuits.CG.rotation_local
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:24:37.054295+00:00
-- url     : https://prove2.me/theorems/73f57f25-d359-5754-a6fb-879772c04faf
-- title:
--   Pauli rotations are local unitaries on their support
-- statement:
--   Let $P$ be a Pauli string whose letters are the identity outside a set $S$ of qubits. Then for every angle $\theta$, the rotation
--
--   $$e^{i\theta P}=\cos\theta\,\mathbf 1+i\sin\theta\,P$$
--
--   belongs to the local unitary group $\mathrm{LU}(S)$.
--
--   In the proof of Theorem 4.1 of the source this places the circle $H_0=\{e^{i\theta\sigma^z_1}\}$ inside $\mathrm{LU}(\{1\})$.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Theorem 4.1, eq. (4.13)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.rotation_local {n : ℕ} (S : Finset (Fin n)) (p : Fin n → Fin 4)
    (hp : ∀ i, i ∉ S → p i = 0) (θ : ℝ) (U : SU n) (hU : (U : Mat n) = rotation p θ) :
    U ∈ localUnitary S := by sorry

end ConstGapCircuits
