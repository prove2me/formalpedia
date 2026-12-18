-- Prove2me | Theorems.hex_ce.hex_89.Thm_ManyBodyChirality_lemma_15
-- name    : ManyBodyChirality.lemma_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:12.666784+00:00
-- url     : https://prove2.me/theorems/ce89461c-5f20-5b76-b0ed-dc16e2f50fcc
-- title:
--   Lemma 15 — a three-qudit $d=p^2$ state that is three-partite chiral under Clifford (corrected: phase of $S_{123}$)
-- statement:
--   Let $p$ be a prime with $p\equiv3\pmod4$, $d=p^2$, and let $\rho_{123}$ be the three-qudit stabilizer mixed state of
--   $$S_{123}=\omega^{t_0}XZ\otimes XZ\otimes XZ,\quad S_{12}=X^p\otimes Z^p\otimes I,\quad S_{23}=I\otimes X^p\otimes Z^p,\quad S_{31}=Z^p\otimes I\otimes X^p ,$$
--   $t_0=\tfrac{3(p+1)}2\bmod p$. Then no tensor product $C_1\otimes C_2\otimes C_3$ of single-qudit Clifford unitaries maps $\rho_{123}$ to $\rho_{123}^*$: the state is three-partite chiral under Clifford operations.
--
--   Differences from the source:
--   - correction: $S_{123}=XZ\otimes XZ\otimes XZ$ → $S_{123}=\omega^{t_0}XZ\otimes XZ\otimes XZ$, $t_0\equiv-3(p-1)/2\pmod p$ (so $t_0=0$, the printed operator, for $p=3$); reason: as printed $S_{123}^p=\omega^{3p(p-1)/2}S_{12}S_{23}S_{31}$; for $p=7$ the group contains the scalars $\omega^{7j}$, so no state is stabilized and $d^{-3}\sum_OO=0$ is trivially mapped to its conjugate; the phase restores the relation $S_{123}^p=S_{12}S_{23}S_{13}$ used in the proof (DISPROOF.md)
--   - encoding: 'three-partite chiral under Clifford' → no tensor product of single-qudit Clifford unitaries maps $\rho_{123}$ to $\rho_{123}^*$; reason: the proof's model, eqs. (197)–(199)
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 54, Lemma 15, eqs. (193)–(196)

import Mathlib
import Definitions.hex_a9.hex_30.Def_ManyBodyChirality_ThreeQuditState

open Matrix

namespace ManyBodyChirality

/-- **Lemma 15** (arXiv:2606.20472v1, p. 54, eqs. (193)–(196)). Let `p` be a prime with
`p ≡ 3 (mod 4)` and `d = p²`. The three-qudit mixed state stabilized by
`S₁₂₃ = XZ ⊗ XZ ⊗ XZ`, `S₁₂ = X^p ⊗ Z^p ⊗ I`, `S₂₃ = I ⊗ X^p ⊗ Z^p`, `S₃₁ = Z^p ⊗ I ⊗ X^p` is
three-partite chiral under Clifford operations: no tensor product `C₁ ⊗ C₂ ⊗ C₃` of single-qudit
Clifford unitaries maps it to its complex conjugate. -/
theorem lemma_15 (p : ℕ) [NeZero (p ^ 2)] (hp : p.Prime) (hp4 : p % 4 = 3) :
    ¬ ∃ C : Fin 3 → Matrix (ZMod (p ^ 2)) (ZMod (p ^ 2)) ℂ, (∀ i, IsClifford (p ^ 2) (C i)) ∧
      prodOp C * rho123 p * (prodOp C)ᴴ = conjM (rho123 p) := by sorry

end ManyBodyChirality
