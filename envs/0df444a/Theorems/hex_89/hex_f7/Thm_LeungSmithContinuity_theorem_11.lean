-- Prove2me | Theorems.hex_89.hex_f7.Thm_LeungSmithContinuity_theorem_11
-- name    : LeungSmithContinuity.theorem_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:40.02192+00:00
-- url     : https://prove2.me/theorems/89f732d0-d3e0-511d-b733-aec16651d224
-- title:
--   Theorem 11: output entropies of $n$ copies of $\epsilon$-close channels differ by at most $n(4\epsilon\log d_B+2H(\epsilon))$
-- statement:
--   Let $\mathcal N,\mathcal M:A'\to B$ be quantum channels between finite-dimensional systems, $d_B=\dim B$, and let $A$ be any finite-dimensional reference system. Let $0\le\epsilon\le1$ with $\|\mathcal N-\mathcal M\|_\diamond\le\epsilon$. Then for every $n\ge0$ and every state $\varphi$ on $A\otimes A'^{\otimes n}$,
--   $$\big|S\big((I\otimes\mathcal N^{\otimes n})(\varphi)\big)-S\big((I\otimes\mathcal M^{\otimes n})(\varphi)\big)\big|\le n\,\big(4\epsilon\log d_B+2H(\epsilon)\big),$$
--   where $S$ is the von Neumann entropy and $H$ the binary entropy, both in bits, and $\|\cdot\|_\diamond$ is the diamond norm of Eq. (2) built on the full 1-norm.
--
--   Differences from the source:
--   - reading: $\|\mathcal N-\mathcal M\|_\diamond\le\epsilon$ with $H(\epsilon)$ the binary entropy, range of $\epsilon$ not stated → $0\le\epsilon\le1$; reason: $H(\epsilon)$ is the binary entropy of a probability and is defined only on $[0,1]$; the bound is stated for every $\epsilon$ in that domain
--   - encoding: Eq. (2): maximum over operators $X$ on $H_{in}\otimes H_{ref}$ with $\|X\|_1=1$ → published `WildeQIT.diamondNorm`: supremum over every finite reference dimension and every density operator of the full trace norm of the output difference; reason: for a difference of channels the maximum is attained on a pure state (as the paper remarks after Eq. (2)), so the values coincide
--   - encoding: channels are linear trace-preserving completely positive maps → Kraus representations `WildeQIT.QChannel`; reason: Choi–Kraus theorem: the same set of maps
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Theorem 11, p. 5

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_88.Def_LeungSmithContinuity_Channels

namespace LeungSmithContinuity

/-- **Theorem 11** (arXiv:0810.4931v2, Sec. III, p. 5). Let `N, M : A' → B` be quantum channels,
`d_B` the finite dimension of `B`, and `A` an auxiliary reference system. If `‖N − M‖_⋄ ≤ ε`, then
for every `n` and every state `φ` on `A ⊗ A'^{⊗n}`,
`|S((I ⊗ N^{⊗n})(φ)) − S((I ⊗ M^{⊗n})(φ))| ≤ n (4ε log d_B + 2H(ε))`.

Formalization note: channels are the published Kraus-form `WildeQIT.QChannel`; `‖·‖_⋄` is the
published `WildeQIT.diamondNorm` (supremum over every finite reference dimension and every density
operator of the full trace norm of the output difference; equal to Eq. (2)). `S` is the von Neumann
entropy in bits (`ShadowTomography.QuantumLB.vnEntropy`) and `H` the binary entropy in bits
(`WildeQIT.binaryEntropy`); `ε ∈ [0, 1]`, the domain of `H`. The reference `A` is any finite system
and `n` any natural number. -/
theorem theorem_11 {A A' B : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] (N M : WildeQIT.QChannel A' B) (ε : ℝ) (hε₀ : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (hNM : WildeQIT.diamondNorm N M ≤ ε) (n : ℕ)
    (φ : Matrix (A × (Fin n → A')) (A × (Fin n → A')) ℂ) (hφ : WildeQIT.IsDensityOperator φ) :
    |ShadowTomography.QuantumLB.vnEntropy (refTensorPowApply N n A φ) -
        ShadowTomography.QuantumLB.vnEntropy (refTensorPowApply M n A φ)| ≤
      (n : ℝ) * (4 * ε * Real.logb 2 (Fintype.card B) + 2 * WildeQIT.binaryEntropy ε) := by sorry

end LeungSmithContinuity
