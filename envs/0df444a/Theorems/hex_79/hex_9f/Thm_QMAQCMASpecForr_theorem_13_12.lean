-- Prove2me | Theorems.hex_79.hex_9f.Thm_QMAQCMASpecForr_theorem_13_12
-- name    : QMAQCMASpecForr.theorem_13_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:55:56.322675+00:00
-- url     : https://prove2.me/theorems/799fd30e-6390-5340-a91f-9fad3173093a
-- title:
--   Theorem 13.12 (p. 84): the purified post-query state is almost a (cT^{10}, v/4)-quasi-even condensate
-- statement:
--   There is a constant $c$ such that for suitably large $n$, for every $T$-query algorithm querying $U$ and every $v\in\mathbb Z_{\ge0}$ that is a multiple of $4$: $\|(\mathrm{id}-\mathrm{QEC}_{(c\cdot T^{10},v/4)})|\psi_{PQ}\rangle\|^2\le\big((T^4/\ell^{1/32})^v+e^{-5T}\big)^2$ (222).
--
--   Differences from the source:
--   - reading: 'squared overlap with the complement of the (c T^{10}, v/4)-low collision subspace that is lower bounded by' and the display <= → the displayed upper bound for (id - QEC_(c T^{10}, v/4))|psi_PQ>; reason: 'lower bounded' is a typo (the display is <=); the subspace is the one of the display
--   - reading: 'there exists a constant c such that for suitably large n' → c and n_0 chosen before l, T, v and the algorithm; reason: Theorem 9.1 applies it with T = vt for all algorithms; the standing convention for 'suitably large n'
--   - encoding: |psi_PQ> given by the expansion (99) → the product form (96) O A ... O A |0>|init>; reason: p. 54: (99) is the expansion of the state (96)
--   - encoding: QEC acting on S → id_A (x) id_U (x) QEC; reason: the projector acts on the S register
--   - encoding: the algorithm's unitary A → a unitary matrix on {0,1} x {0,1}^n x W, W finite; reason: Part IV, p. 54
-- source:
--   arXiv:2511.09551v2, Theorem 13.12, p. 84

import Mathlib
import Definitions.hex_7a.hex_18.Def_QMAQCMASpecForr_Section13

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Theorem 13.12** (arXiv:2511.09551v2, p. 84). There is a constant `c` such that for suitably
large `n`, for every `T`-query algorithm querying `U` and every `v ∈ ℤ_{≥0}` that is a multiple of
`4`, the purified post-query state satisfies
`‖(id − QEC_(c·T^{10}, v/4))|ψ_PQ⟩‖² ≤ ((T⁴/ℓ^{1/32})^v + e^{−5T})²` (222). -/
theorem theorem_13_12 :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (ℓ T v : ℕ), 1 ≤ ℓ → 4 ∣ v →
      ∀ (W : Type) [Fintype W] [DecidableEq W] [Inhabited W]
        (A : Matrix (Reg n W) (Reg n W) ℂ), A ∈ Matrix.unitaryGroup (Reg n W) ℂ →
        vnorm ((1 - onUS (QEC (ℓ := ℓ) (c * (T : ℝ) ^ 10) ((v : ℝ) / 4))) *ᵥ psiPQ A T) ^ 2 ≤
          (((T : ℝ) ^ 4 / (ℓ : ℝ) ^ ((1 : ℝ) / 32)) ^ v + Real.exp (-5 * (T : ℝ))) ^ 2 := by sorry

end QMAQCMASpecForr
