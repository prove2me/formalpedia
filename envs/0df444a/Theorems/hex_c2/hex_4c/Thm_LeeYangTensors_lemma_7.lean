-- Prove2me | Theorems.hex_c2.hex_4c.Thm_LeeYangTensors_lemma_7
-- name    : LeeYangTensors.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:54.868486+00:00
-- url     : https://prove2.me/theorems/c24c7888-9793-5d76-9e7a-c0fcc4dec61c
-- title:
--   Lemma 7: $|z\rangle\langle z|-X^{\otimes n}|z^*\rangle\langle z^*|X^{\otimes n}\in LY(1)$ (corrected: $n\ge1$)
-- statement:
--   Let $n\ge1$ and $z\in D_1^n$, i.e. $|z_a|<1$ for all $a$. Let $|z\rangle=\bigotimes_{a=1}^n(|0\rangle+z_a^*|1\rangle)$ and $|z^*\rangle=\bigotimes_{a=1}^n(|0\rangle+z_a|1\rangle)$, and define the Hermitian operator
--
--   $$
--   P=|z\rangle\langle z|-X^{\otimes n}|z^*\rangle\langle z^*|X^{\otimes n}.
--   $$
--
--   Then $P\in LY(1)$.
--
--   This provides a large family of Hermitian Lee-Yang observables of radius one, including $|0^n\rangle\langle0^n|-|1^n\rangle\langle1^n|$ at $z=0$.
--
--   Differences from the source:
--   - correction: any n (n = 0 not excluded) → n ≥ 1; reason: for n = 0, |z⟩ = 1 and P = 1 − 1 = 0 ∉ LY(1); the proof's product formula (20) gives ⟨u|P|v⟩ = 0 there. Excluded case: n = 0 only
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Lemma 7, p. 10; proof p. 11

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit

namespace LeeYangTensors

theorem lemma_7 {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (hz : ∀ a, ‖z a‖ < 1) :
    IsLY 1 (opTensor (lemma7Operator z)) := by sorry

end LeeYangTensors
