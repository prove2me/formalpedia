-- Prove2me | Theorems.hex_4f.hex_ef.Thm_SparseHamSim_corollary_1
-- name    : SparseHamSim.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:13.352124+00:00
-- url     : https://prove2.me/theorems/4feffe92-1727-5b58-907c-48d0dae9b0a4
-- title:
--   Corollary 1 — no general integrator for $H=H_1+H_2$ reaches error $\le1/4$ with $N_{\exp}<\tau/2\pi$
-- statement:
--   For every positive integer $N$, split $H_X=H_1^X+H_2^X$ (the couplings with $j$ even, resp. odd), take $t=\pi$, so $\tau=\pi N/2$. For every list $((j_1,t_1),\dots,(j_L,t_L))$ with $j_l\in\{1,2\}$, $t_l\in\mathbb R$, chosen independently of $X$, with $L<\tau/2\pi$, there is $X\in\{0,1\}^N$ such that $\prod_l e^{-iH^X_{j_l}t_l}|0,0\rangle$ is at trace distance more than $1/4$ from $e^{-i\pi H_X}|0,0\rangle$.
--
--   (Paper: There is no general integrator for Hamiltonians of the form $H=H_1+H_2$ such that (trace distance) error $\le1/4$ may be achieved with the number of exponentials $N_{\exp}<\tau/2\pi$. By general integrator we mean an integrator that depends only on $\tau$, and not the Hamiltonian.)
--
--   Differences from the source:
--   - reading: 'no general integrator for Hamiltonians of the form H = H_1 + H_2' → for every N ≥ 1 and the family H_X = H_1^X + H_2^X of the proof (even-j / odd-j couplings, t = π, τ = πN/2), every X-independent list of length < τ/2π fails for some X; reason: the proof (p. 5) takes H as in the proof of Theorem 3; a general integrator depends only on τ, which is πN/2 for every X
--   - generalization: error ≤ 1/4 (maximum trace-distance error over input states) cannot be achieved → for some X the error on the single input |0,0⟩ exceeds 1/4; reason: an error > 1/4 on one input implies maximum error > 1/4, so this is the paper's claim with a stronger conclusion
--   - encoding: j_l ∈ {1, 2} → j_l ∈ Fin 2 (0 ↦ H_1, 1 ↦ H_2); reason: 0-based index; same lists
-- source:
--   Berry, Ahokas, Cleve, Sanders, Efficient quantum algorithms for simulating sparse Hamiltonians, arXiv:quant-ph/0508139v2, Corollary 1, p. 5

import Mathlib
import Definitions.hex_1e.hex_7e.Def_SparseHamSim_HardFamily

namespace SparseHamSim

open Matrix

/-- **Corollary 1** (arXiv:quant-ph/0508139v2, Corollary 1, p. 5). For every positive integer `N`,
write `H_X = H_1^X + H_2^X` (couplings with `j` even, resp. odd), `t = π` and `τ = πN/2`. No
general integrator — a list `((j_1, t_1), …, (j_L, t_L))`, `j_l ∈ {1, 2}`, `t_l ∈ ℝ`, fixed
independently of `X` — with fewer than `τ/2π` exponentials achieves trace-distance error
`≤ 1/4` for every `X`: for some `X` the output `∏_l e^{−iH^X_{j_l}t_l}|0, 0⟩` is at trace
distance more than `1/4` from `e^{−iπH_X}|0, 0⟩`. -/
theorem corollary_1 (N : ℕ) (hN : 0 < N) (L : List (Fin 2 × ℝ))
    (hL : (L.length : ℝ) < (Real.pi * N / 2) / (2 * Real.pi)) :
    (∀ X : Fin N → Bool, hX N X = hxEven N X + hxOdd N X) ∧
    ∃ X : Fin N → Bool,
      1 / 4 < traceDist (pureState (pfUnitary (hxPair N X) L *ᵥ e00 N))
        (pureState (evol (hX N X) Real.pi *ᵥ e00 N)) := by sorry

end SparseHamSim
