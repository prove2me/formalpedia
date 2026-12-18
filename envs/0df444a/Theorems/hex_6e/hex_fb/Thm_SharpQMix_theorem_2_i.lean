-- Prove2me | Theorems.hex_6e.hex_fb.Thm_SharpQMix_theorem_2_i
-- name    : SharpQMix.theorem_2_i
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:17.648654+00:00
-- url     : https://prove2.me/theorems/6efb1ec0-c180-5528-9773-fb96cbeafdf7
-- title:
--   Theorem 2 (i) — small incremental mixing with optimal constant: $|\Lambda(\mathcal E,H)|\le\|H\|h_2(p)$
-- statement:
--   In finite dimension, let $\mathcal E=\{(1-p,\rho_1),(p,\rho_2)\}$ be a binary ensemble of density matrices, $p\in[0,1]$, $H$ a Hamiltonian (Hermitian), $\bar\rho(t)=(1-p)\rho_1+p\,e^{itH}\rho_2e^{-itH}$, and let the **mixing rate** be $\Lambda(\mathcal E,H)=\frac{d}{dt}S(\bar\rho(t))|_{t=0}$ with $S$ the von Neumann entropy. Then the rate exists and
--
--   $$
--   |\Lambda(\mathcal E,H)|\le\|H\|\,h_2(p),
--   $$
--
--   and the right-hand side cannot be improved to $c\|H\|h_2(p)$ with $c<1$: for every $c<1$ some finite-dimensional binary ensemble and Hamiltonian have $|\Lambda(\mathcal E,H)|>c\|H\|h_2(p)$.
--
--   This settles Bravyi's small incremental mixing conjecture with the optimal constant.
--
--   Differences from the source:
--   - encoding: rate $\frac{d}{dt}S(\bar\rho(t))|_{t=0}$ → existence of $\Lambda$ with `HasDerivAt` of $t\mapsto S(\bar\rho(t))$ at $0$, stated in the conclusion; reason: the rate is the derivative; asserting it exists avoids the junk value of `deriv` at a non-differentiable point
--   - encoding: $S(\rho)=-\operatorname{Tr}\rho\log\rho$ → the published `FuchsThesis.Holevo.vnEntropy`, $-\sum_j\lambda_j\ln\lambda_j$ over the eigenvalues; reason: the same function on Hermitian matrices, natural logarithm and $0\log0=0$
--   - encoding: $\|H\|$ → operator norm of $H$ on $\mathbb C^n$ with the Euclidean norm; reason: the paper's operator norm (p. 1)
--   - reading: 'cannot be improved to $c\|H\|h_2(p)$ with $c<1$' → for every $c<1$ there are a dimension $m$, density matrices $\rho_1,\rho_2$, $p\in[0,1]$ and Hermitian $H$ on $\mathbb C^m$ with $c\|H\|h_2(p)<|\Lambda|$; reason: the improved bound fails universally exactly when a counterexample exists for each $c<1$ (the proof's witnesses come from family (17))
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, Theorem 2 (i), p. 3 (PDF p. 3)

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Definitions.hex_7a.hex_50.Def_SharpQMix_Rates
import Definitions.hex_3d.hex_7a.Def_FuchsThesis_Holevo_vnEntropy

open Matrix
open scoped ComplexOrder

namespace SharpQMix

/-- **Theorem 2 (i)** (arXiv:2609.39814v1, Eq. (21), p. 3). In finite dimension, for every binary
ensemble `E = {(1 − p, ρ₁), (p, ρ₂)}` and Hamiltonian `H`, the mixing rate
`Λ(E, H) = d/dt S(ρ̄(t))|_{t=0}`, `ρ̄(t) = (1 − p)ρ₁ + p e^{itH} ρ₂ e^{−itH}`, exists and satisfies
`|Λ(E, H)| ≤ ‖H‖ h₂(p)`; and the right-hand side cannot be improved to `c ‖H‖ h₂(p)` with `c < 1`. -/
theorem theorem_2_i :
    (∀ {n : Type} [Fintype n] [DecidableEq n] (ρ₁ ρ₂ Hm : Matrix n n ℂ) (p : ℝ),
      IsDensity ρ₁ → IsDensity ρ₂ → p ∈ Set.Icc (0 : ℝ) 1 → Hm.IsHermitian →
      ∃ Λ : ℝ, HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (binaryMix p ρ₁ ρ₂ Hm t)) Λ 0 ∧
        |Λ| ≤ opNorm Hm * Real.binEntropy p) ∧
    (∀ c : ℝ, c < 1 →
      ∃ (m : ℕ) (ρ₁ ρ₂ Hm : Matrix (Fin m) (Fin m) ℂ) (p : ℝ),
        IsDensity ρ₁ ∧ IsDensity ρ₂ ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧ Hm.IsHermitian ∧
        ∃ Λ : ℝ, HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (binaryMix p ρ₁ ρ₂ Hm t)) Λ 0 ∧
          c * (opNorm Hm * Real.binEntropy p) < |Λ|) := by sorry

end SharpQMix
