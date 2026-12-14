-- Prove2me | Theorems.hex_5f.hex_ce.Thm_BosonAntiConc_proposition_4
-- name    : BosonAntiConc.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:33.766326+00:00
-- url     : https://prove2.me/theorems/5fce1d7d-6ada-5758-94d5-191cd76415d0
-- title:
--   Proposition 4 — $R_k$ is the Hilbert–Schmidt adjoint of $L_k$
-- statement:
--   For every $k\ge1$, the raising map is the Hilbert–Schmidt adjoint of the lowering map:
--   $$\langle A,L_k(B)\rangle=\langle R_k(A),B\rangle,\qquad\text{i.e.}\qquad \mathrm{Tr}\big[A^\dagger L_k(B)\big]=\mathrm{Tr}\big[R_k(A)^\dagger B\big],$$
--   for all $A\in W_{k-1}$ and $B\in W_k$.
--
--   This duality gives the orthogonal decomposition of Proposition 5.
--
--   **Formalization Note** `lowerMap m k` and `raiseMap m k` are the paper's $L_{k+1}$ and $R_{k+1}$.
--
--   Differences from the source:
--   - encoding: for a fixed k ≥ 0 → k ≥ 1 via lowerMap m k = L_{k+1}, raiseMap m k = R_{k+1}; reason: for k = 0 there is no W_{−1}, so the identity is vacuous
--   - generalization: m ≥ 1 modes (implicit) → every m ∈ ℕ, including the degenerate m = 0; reason: all objects are trivial at m = 0; for m ≥ 1 the statement is the source's
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section B 3, Proposition 4, p. 23

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Proposition 4** (arXiv:2604.14323v1, Proposition 4, p. 23). For every `k ≥ 1`, the raising
map `R_k` is the Hilbert–Schmidt adjoint of the lowering map `L_k`:
`⟨A, L_k(B)⟩ = ⟨R_k(A), B⟩`, i.e. `Tr[A† L_k(B)] = Tr[R_k(A)† B]`, for all `A ∈ W_{k−1}`,
`B ∈ W_k`. (`lowerMap m k`, `raiseMap m k` are the paper's `L_{k+1}`, `R_{k+1}`.) -/
theorem proposition_4 (m k : ℕ) (A : Op m k) (B : Op m (k + 1)) :
    (Aᴴ * lowerMap m k B).trace = ((raiseMap m k A)ᴴ * B).trace := by sorry

end BosonAntiConc
