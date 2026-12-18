-- Prove2me | Theorems.hex_96.hex_a4.Thm_RedundancyFreeHam_eq_62_65
-- name    : RedundancyFreeHam.eq_62_65
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:34.926429+00:00
-- url     : https://prove2.me/theorems/96a445d3-13a2-5324-b6fc-3b06deb94631
-- title:
--   Eqs. (62)–(65): the canonical realization of $K_{d,d}$ is NPT at $\beta=2/d$, with the partially transposed block (64) and eigenvalue (65)
-- statement:
--   Let $d\ge2$ be even and let $H=\sum_{i\in L}X_i+\sum_{j\in R}X_j\prod_{i\in L}Z_i$ be the canonical realization (2) of the complete bipartite anticommutation graph $K_{d,d}$, all vertices of $L$ ordered before those of $R$, with unit couplings (Eq. (62)). Let $L_1$ be the first $d/2$ qubits of $L$. Then the Gibbs state $e^{-\beta H}/\operatorname{Tr}e^{-\beta H}$ at
--
--   $$\beta=\frac2d$$
--
--   is NPT across $L_1\,|\,(L_2\cup R)$. This canonical redundancy-free Hamiltonian is therefore entangled already at inverse temperature $O(1/d)$.
--
--   The computation behind it: restricting to the sector $X_j=+1$ ($j\in R$) and applying a Hadamard to each qubit of $L$ gives $G_d=\sum_{i=1}^dZ_i+dX_1\cdots X_d$ (63). For every $\beta\ge0$ the partial transpose on the first $d/2$ qubits of the unnormalized Gibbs operator $e^{-\beta G_d}$ contains, on the strings $|1^{d/2}0^{d/2}\rangle$ and $|0^{d/2}1^{d/2}\rangle$, the block
--
--   $$\begin{pmatrix}\cosh(\beta d)&-\sinh(\sqrt2\beta d)/\sqrt2\\-\sinh(\sqrt2\beta d)/\sqrt2&\cosh(\beta d)\end{pmatrix}\qquad(64)$$
--
--   (all other entries in these rows and columns vanish), and it has the eigenvalue $\cosh(\beta d)-\frac1{\sqrt2}\sinh(\sqrt2\beta d)$ (65).
--
--   Differences from the source:
--   - encoding: d even → d even and d ≥ 2; reason: d = 0 gives the empty graph and β = 2/d undefined
-- source:
--   arXiv:2610.03697v1, Eqs. (62)-(65) (Section V B, canonical K_{d,d} example), p. 19 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Eqs. (62)-(65), p. 19)

import Mathlib
import Definitions.hex_46.hex_df.Def_RedundancyFreeHam_Examples

namespace RedundancyFreeHam

/-- **Canonical `K_{d,d}` example** (arXiv:2610.03697v1, Eqs. (62)–(65), p. 19). For every even
`d ≥ 2`, the Gibbs state at `β = 2/d` of the canonical realization of the complete bipartite
anticommutation graph `K_{d,d}` (all `L` vertices before all `R` vertices, unit couplings) is NPT
across `L_1 | (L_2 ∪ R)`, where `L_1` is the first `d/2` qubits of `L`. Moreover, for every
`β ≥ 0`, the partial transpose on the first `d/2` qubits of the unnormalized Gibbs operator
`e^{−βG_d}` of the conditional Hamiltonian `G_d = Σ_i Z_i + d X_1⋯X_d` (Eq. (63)) contains the block
`[[cosh(βd), −sinh(√2βd)/√2], [−sinh(√2βd)/√2, cosh(βd)]]` on the strings `1^{d/2}0^{d/2}` and
`0^{d/2}1^{d/2}` (Eq. (64)), and has the eigenvalue `cosh(βd) − sinh(√2βd)/√2` (Eq. (65)). -/
theorem eq_62_65 (d : ℕ) (hd : 2 ≤ d) (heven : Even d) :
    IsNPT (bipL1 d) (gibbsState (2 / d) (bipHam d)) ∧
    ∀ β : ℝ, 0 ≤ β →
      let M := ptranspose (condL1 d) (NormedSpace.exp (-(β : ℂ) • condHam d))
      M (condStr d true) (condStr d true) = ((Real.cosh (β * d) : ℝ) : ℂ) ∧
      M (condStr d false) (condStr d false) = ((Real.cosh (β * d) : ℝ) : ℂ) ∧
      M (condStr d true) (condStr d false) =
        ((-(Real.sinh (Real.sqrt 2 * β * d) / Real.sqrt 2) : ℝ) : ℂ) ∧
      M (condStr d false) (condStr d true) =
        ((-(Real.sinh (Real.sqrt 2 * β * d) / Real.sqrt 2) : ℝ) : ℂ) ∧
      (∀ x y, (x = condStr d true ∨ x = condStr d false) → y ≠ condStr d true →
        y ≠ condStr d false → M x y = 0 ∧ M y x = 0) ∧
      Module.End.HasEigenvalue (Matrix.toLin' M)
        (((Real.cosh (β * d) - Real.sinh (Real.sqrt 2 * β * d) / Real.sqrt 2 : ℝ)) : ℂ) := by sorry

end RedundancyFreeHam
