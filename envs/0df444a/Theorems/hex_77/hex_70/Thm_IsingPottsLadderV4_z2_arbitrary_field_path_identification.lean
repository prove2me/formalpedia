-- Prove2me | Theorems.hex_77.hex_70.Thm_IsingPottsLadderV4_z2_arbitrary_field_path_identification
-- name    : IsingPottsLadderV4.z2_arbitrary_field_path_identification
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:40:28.214049+00:00
-- url     : https://prove2.me/theorems/7770496c-12a4-54c9-98ea-7b7713b5eb5f
-- title:
--   Z2 arbitrary field path identification: Theorem 1a (Truly Non-Circular Open AND Periodic `2^(n+1)` Boltzmann Path-Sum Identification):
-- statement:
--   Theorem 1a (Truly Non-Circular Open AND Periodic `2^(n+1)` Boltzmann Path-Sum Identification):
--       For EVERY `2×2` bond kernel `K : Bool → Bool → Int`, EVERY `n : Nat`, and boundary observables `f, g`:
--       1. Open chain: explicit sum of `f(σ_0) * g(σ_n) * ∏_{k=0}^{n-1} K(σ_k, σ_{k+1})` over all `2^(n+1)`
--          spin histories equals `<f, T_K^n g>`.
--       2. Periodic ring: explicit sum of `(∏_{k=0}^{n-1} K(σ_k, σ_{k+1})) * K(σ_n, σ_0)` over all `2^(n+1)`
--          ring spin configurations equals `Tr(T_K^(n+1))`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.z2_arbitrary_field_path_identification` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L246-L305

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.z2_arbitrary_field_path_identification (K : Bool → Bool → Int) (f g : Bool → Int) (n : Nat) :
    let T : Mat2 := ⟨K false false, K false true, K true false, K true true⟩
    microscopicOpenPathSum [false, true] K f g n =
      mat2Quad (mat2Pow T n) (f false) (f true) (g false) (g true) ∧
    microscopicPeriodicPathSum [false, true] K n =
      mat2Tr (mat2Pow T (n + 1)) := by sorry
