-- Prove2me | Theorems.hex_b3.hex_e6.Thm_HypercubeBirkhoffGapV3_walsh_orthogonality
-- name    : HypercubeBirkhoffGapV3.walsh_orthogonality
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:29:11.231713+00:00
-- url     : https://prove2.me/theorems/b3e6ff94-b636-5951-a207-31c350681f74
-- title:
--   Walsh orthogonality: Theorem 4b (Exact Walsh-Hadamard Orthogonality `∑_{k < 2^L} χ_S(k) * χ_T(k) = 2^L * δ_{S, T}`):
-- statement:
--   Theorem 4b (Exact Walsh-Hadamard Orthogonality `∑_{k < 2^L} χ_S(k) * χ_T(k) = 2^L * δ_{S, T}`):
--       Proves that the `2^L` Walsh characters form an orthogonal basis of `R^{2^L}`, so Theorem 4a accounts for
--       ALL `2^L` eigenvalues of `K_{a, b, L}` with exact multiplicity!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeBirkhoffGapV3.walsh_orthogonality` from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L932-L1041

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.walsh_orthogonality (L S T : Nat) (hS : S < 2 ^ L) (hT : T < 2 ^ L) :
    sumFin (fun k => walshChar S k L * walshChar T k L) (2 ^ L) =
    if S = T then (2 ^ L : Int) else 0 := by sorry
