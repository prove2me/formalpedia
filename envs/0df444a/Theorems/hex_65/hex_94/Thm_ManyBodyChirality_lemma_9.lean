-- Prove2me | Theorems.hex_65.hex_94.Thm_ManyBodyChirality_lemma_9
-- name    : ManyBodyChirality.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:34.148475+00:00
-- url     : https://prove2.me/theorems/659422db-7213-51b9-9eb2-7ff3ef2fd262
-- title:
--   Lemma 9 — a transversal Clifford maps $\rho$ to $\rho^*$ when $\mathcal A_d^{(k)}\simeq\mathcal A_d^{(-k)}$
-- statement:
--   Let $k$ be coprime to $d$ and suppose $\mathcal A_d^{(k)}\simeq\mathcal A_d^{(-k)}$. Then there is a single-qudit Clifford unitary $V$ such that, on every honeycomb torus, the transversal (depth-1) operator $V^{\otimes n}$ maps the $\mathbb Z_d^{(k)}$ stabilizer mixed state to its complex conjugate:
--   $$V^{\otimes n}\,\rho\,(V^{\otimes n})^\dagger=\rho^* .$$
--
--   This is the non-chiral direction of Theorem 2.
--
--   Differences from the source:
--   - reading: the honeycomb lattice of Definition 5 (no boundary condition stated) → the honeycomb torus with $L=3(m+1)$ faces per side; reason: the paper fixes no boundary condition; $3\mid L$ keeps the face 3-colouring and the bipartition global
--   - generalization: qudits of dimension $d\ge 2$ → every $d\ge1$; reason: $d=1$ is the trivial one-dimensional case; the statement specializes to the paper's for $d\ge2$
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 33, Lemma 9, eqs. (123)–(125)

import Mathlib
import Definitions.hex_5f.hex_eb.Def_ManyBodyChirality_LocalCircuit

open Matrix

namespace ManyBodyChirality

/-- **Lemma 9 (LO-non-chirality)** (arXiv:2606.20472v1, p. 33). If `d` and `k` are coprime and
`A_d^{(k)} ≃ A_d^{(-k)}`, there is a single-qudit Clifford unitary `V` whose transversal product
`V^{⊗n}` (a depth-1 circuit) maps the `ℤ_d^{(k)}` stabilizer mixed state to its complex conjugate on
every honeycomb torus: `V^{⊗n} ρ (V^{⊗n})† = ρ*`. -/
theorem lemma_9 (d : ℕ) [NeZero d] (k : ℤ) (hk : Int.gcd k d = 1)
    (hiso : (Zkd d k).Iso (Zkd d (-k))) :
    ∃ V : Matrix (ZMod d) (ZMod d) ℂ, IsClifford d V ∧
      ∀ m : ℕ, prodOp (fun _ : Vert m => V) * rho d k m * (prodOp fun _ : Vert m => V)ᴴ =
        conjM (rho d k m) := by sorry

end ManyBodyChirality
