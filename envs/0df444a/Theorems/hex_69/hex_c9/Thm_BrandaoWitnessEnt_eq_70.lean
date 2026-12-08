-- Prove2me | Theorems.hex_69.hex_c9.Thm_BrandaoWitnessEnt_eq_70
-- name    : BrandaoWitnessEnt.eq_70
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:54:00.777787+00:00
-- url     : https://prove2.me/theorems/69c949f9-76ab-5978-a09f-054f2d10319a
-- title:
--   Eq. (70) — $LE_{n:1}$ is monotone under separable channels and weakly subadditive; the same for $E^{PPT}_{n:1}$
-- statement:
--   Let $LE_{n:1}(\rho)=\log_2(1+E_{n:1}(\rho))$ (Eq. (69)) and $LE^{PPT}_{n:1}=\log_2(1+E^{PPT}_{n:1})$.
--   * (a) For every $n\ge0$, every trace-preserving separable channel $\Lambda$ and every density operator $\rho$: $LE_{n:1}(\Lambda(\rho))\le LE_{n:1}(\rho)$.
--   * (b) For every $n\ge1$: $LE_{n:1}(\rho\otimes\rho)\le2LE_{n:1}(\rho)$, with $\rho\otimes\rho$ across $AA':BB'$.
--   * (c) Proposition 8, (a) and (b) hold with $E^{PPT}_{n:1}$ in place of $E_{n:1}$.
--
--   Differences from the source:
--   - reading: "non-increasing under trace preserving separable operations" (no range of n) → every n ≥ 0; reason: E_{n:1} is defined for n ≥ 0, and monotonicity follows from Proposition 1 for every such n
--   - reading: "Note that the same results are also valid to E^{PPT}_{n:1}" → clause (c): Proposition 8, (a) and (b) for E^{PPT}_{n:1}; reason: the "results" are Proposition 8 and the two properties of LE
--   - encoding: ρ ⊗ ρ → bipTensor ρ ρ across AA′ : BB′; reason: the bipartite reading of the two copies
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Eq. (70), p. 12

import Mathlib
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Eq. (70)** (p. 12). With `LE_{n:1} = log₂(1 + E_{n:1})` (Eq. (69)):
(a) for every `n ≥ 0`, `LE_{n:1}` does not increase under trace-preserving separable channels;
(b) for every `n ≥ 1`, `LE_{n:1}(ρ ⊗ ρ) ≤ 2 LE_{n:1}(ρ)`;
(c) Proposition 8, (a) and (b) hold with `E^{PPT}_{n:1}` in place of `E_{n:1}`. -/
theorem eq_70 {a b a' b' : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] :
    (∀ n : ℝ, 0 ≤ n → ∀ (N : ℕ) (A : Fin N → Matrix a' a ℂ) (B : Fin N → Matrix b' b ℂ),
      IsSepChannel A B → ∀ ρ : Matrix (a × b) (a × b) ℂ, IsDensity ρ →
        LE n (sepChannel A B ρ) ≤ LE n ρ) ∧
    (∀ n : ℝ, 1 ≤ n → ∀ ρ : Matrix (a × b) (a × b) ℂ, IsDensity ρ →
      LE n (bipTensor ρ ρ) ≤ 2 * LE n ρ) ∧
    ((∀ n : ℝ, 1 ≤ n → ∀ ρ : Matrix (a × b) (a × b) ℂ, IsDensity ρ →
        bipEPPTnm n 1 (bipTensor ρ ρ) ≤ bipEPPTnm n 1 ρ ^ 2 + 2 * bipEPPTnm n 1 ρ) ∧
      (∀ n : ℝ, 0 ≤ n → ∀ (N : ℕ) (A : Fin N → Matrix a' a ℂ) (B : Fin N → Matrix b' b ℂ),
        IsSepChannel A B → ∀ ρ : Matrix (a × b) (a × b) ℂ, IsDensity ρ →
          LEPPT n (sepChannel A B ρ) ≤ LEPPT n ρ) ∧
      (∀ n : ℝ, 1 ≤ n → ∀ ρ : Matrix (a × b) (a × b) ℂ, IsDensity ρ →
        LEPPT n (bipTensor ρ ρ) ≤ 2 * LEPPT n ρ)) := by sorry

end BrandaoWitnessEnt
