-- Prove2me | Theorems.hex_a0.hex_d3.Thm_LatticeLindbladSim_abstract_depth
-- name    : LatticeLindbladSim.abstract_depth
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:07.918158+00:00
-- url     : https://prove2.me/theorems/a0d37d65-aa42-5d49-8b31-0bc1e40d0697
-- title:
--   Abstract, main result (corrected: max(1,t)) — lattice Lindbladian dynamics by geometrically local circuits of depth O(max(1,t) polylog(N max(1,t)/ε))
-- statement:
--   Fix the local dimension $d$. There are constants $C>0$ and $k\in\mathbb N$, depending only on $d$, such that for every $N\ge1$, $t>0$, $0<\varepsilon<1$ and every 1D nearest-neighbour Lindbladian on $N$ qudits obeying Eqs. (1)–(2), some geometrically local circuit (the circuit model of Theorem 2.1: one- and two-register unitaries at the same or adjacent sites, ancilla resets, ancillas traced out) has channel $\mathcal E$ with $\|\mathcal E-e^{t\mathcal L}\|_\diamond\le\varepsilon$ and depth (number of layers, each a set of operations on pairwise disjoint registers) at most $C\max(1,t)\log(2+N\max(1,t)/\varepsilon)^k$.
--
--   Differences from the source:
--   - correction: O(Nt polylog(Nt/ε)) gates (resp. depth O(t polylog(Nt/ε))) for every evolution time t → t replaced by max(1, t) in the bounds; reason: false as printed for t ≪ 1: for t = 1/N and h_e = Z_x Z_{x+1} the printed bound allows only polylog(1/ε) gates, touching polylog many sites S; two basis inputs that agree on S (all-0 and alternating outside S) acquire a relative phase ≈ 2 rad under exp(t𝓛) but none under the circuit, so the diamond error is Ω(1); the proof writes e^{𝓛t} = (e^{𝓛t₀})^{t/t₀} with at least one full step t₀ = Θ(1/polylog). For t ≥ 1 the bound is the printed one
--   - reading: O(·), poly(·), polylog(·) in the abstract's depth bound → ∃ constants C > 0 and k ∈ ℕ (depending only on d), chosen before every other parameter, with cost ≤ C·(2 + Σ arguments)^k; log(1/x) read as log(2/x), log T as log(2T); reason: the standard meaning of a uniform asymptotic bound; the additive constants keep the bound meaningful at the boundary of the parameter range
--   - reading: lattice Lindbladians (abstract) → the 1D nearest-neighbour chain of Section 2.1, Eqs. (1)–(2); reason: the paper states and proves the 1D case; the higher-dimensional extension of §3.7 is an informal remark
--   - reading: O(polylog(Nt/ε)) ancillas per site → every site carries A ancilla qubits, A ≤ C log(2 + N max(1,t)/ε)^k; an ancilla may be reset (traced out and re-prepared in |0⟩) mid-circuit, each reset counting as an operation; reason: Discussion p. 28: without refreshing the algorithm uses O(t polylog(Nt/ε)) ancillas per site, and whether O(polylog) is possible then is posed as open; the paper's count therefore reuses ancillas
--   - reading: geometrically local single- and two-site gates → an operation is an arbitrary unitary on one elementary register (the site's qudit or one ancilla qubit), an arbitrary unitary on two distinct registers at the same or adjacent sites, or a reset; operations of one layer act on disjoint registers; reason: the stronger reading of 'single and two-site gates'; a gate on two whole sites with their polylog ancilla registers would make the gate count meaningless
--   - reading: accuracy ε (range not stated) → 0 < ε < 1; reason: the theorem is an asymptotic statement for small ε; for ε ≥ 1 it follows from ε = 1/2
--   - encoding: N qudits on sites 1..N, edges (x, x+1) → N = n + 1 sites Fin (n+1) (0-based), edges Fin n, edge x joining sites x and x + 1; reason: indexing only; N ≥ 1 is built in
--   - encoding: at most d⁴ − 1 jump operators per edge → exactly d⁴ − 1 jump operators per edge (LindbladData.L e : Fin (d⁴−1) → Op), unused ones zero; reason: zero jump operators contribute nothing to 𝓛 or to the dilation; every family of at most d⁴−1 jumps is padded
--   - encoding: diamond norm ‖S‖_◇ (sup over all reference dimensions) → platform RandomDimReduction.Channel.diamond: sup_{‖Y‖₁ ≤ 1} ‖(id ⊗ S)(Y)‖₁ with reference dimension equal to the input dimension, unhalved, valued in ℝ≥0∞; reason: for linear maps a reference of the input dimension attains the supremum, so the value is the same; ℝ≥0∞ avoids a junk real supremum
--   - encoding: exp(L t) → superExp t 𝓛: the matrix exponential of t·(matrix of 𝓛 in the matrix-unit basis), read back as a superoperator; reason: the superoperator exponential of a linear map on a finite-dimensional space is basis independent
-- source:
--   arXiv:2609.36203v1, Abstract (main result: circuit depth O(t polylog(Nt/ε))), p. 1

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model

set_option autoImplicit false

open scoped ENNReal

namespace LatticeLindbladSim

/-- **Main result of the abstract** (arXiv:2609.36203v1, Abstract, p. 1), corrected at small `t`.
Fix the local dimension `d`. There are constants `C > 0` and `k` (depending only on `d`) such
that for every number of sites `N = n + 1 ≥ 1`, every time `t > 0`, every accuracy
`0 < ε < 1` and every 1D nearest-neighbour Lindbladian obeying Eqs. (1)–(2), some
geometrically local circuit (same model as Theorem 2.1) has a channel `E` with
`‖E − exp(t𝓛)‖_◇ ≤ ε` and depth (number of layers of operations on disjoint registers) at most
`C·max(1,t)·log(2 + N·max(1,t)/ε)^k`. -/
theorem abstract_depth (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ (n : ℕ) (t ε : ℝ), 0 < t → 0 < ε → ε < 1 →
      ∀ D : LindbladData n d, D.Admissible →
        ∃ c : LatticeCircuit (n + 1) d,
          RandomDimReduction.Channel.diamond (fun X => c.channel X - lindbladExp D t X)
              ≤ ENNReal.ofReal ε ∧
            (c.depth : ℝ) ≤ C * max 1 t * Real.log (2 + ((n : ℝ) + 1) * max 1 t / ε) ^ k := by sorry

end LatticeLindbladSim
