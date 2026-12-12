-- Prove2me | Theorems.hex_66.hex_0c.Thm_HypercubeBirkhoffGapV3_kronecker_walsh_exact_spectrum
-- name    : HypercubeBirkhoffGapV3.kronecker_walsh_exact_spectrum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:29:05.518333+00:00
-- url     : https://prove2.me/theorems/660c476c-6cec-58b6-9b9f-bbb79a06d411
-- title:
--   Kronecker walsh exact spectrum: Theorem 4a (Exact Walsh-Hadamard Eigen-Decomposition of `K_{a, b, L}` for ALL `L : Nat` and ALL `S`):
-- statement:
--   Theorem 4a (Exact Walsh-Hadamard Eigen-Decomposition of `K_{a, b, L}` for ALL `L : Nat` and ALL `S`):
--       For EVERY `L : Nat`, EVERY subset bitmask `S`, EVERY `a, b : Int`, and EVERY vertex `i < 2^L`:
--       `∑_{k < 2^L} K_{a, b, L}(i, k) * χ_S(k) = (a + b)^(L - |S|) * (a - b)^|S| * χ_S(i)`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeBirkhoffGapV3.kronecker_walsh_exact_spectrum` from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L867-L930

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.kronecker_walsh_exact_spectrum (a b : Int) (S L : Nat) :
    ∀ i, sumFin (fun k => kronKernel a b i k L * walshChar S k L) (2 ^ L) =
         kronEig a b S L * walshChar S i L := by sorry
