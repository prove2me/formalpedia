-- Prove2me | Theorems.hex_b8.hex_66.Thm_AtlasLightBending_vacuum_iff_gamma_one
-- name    : AtlasLightBending.vacuum_iff_gamma_one
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-29T17:15:20.260815+00:00
-- url     : https://prove2.me/theorems/b866e956-25bb-5caa-908f-b1adc8971e90
-- title:
--   Linearized vacuum selects the spatial-curvature parameter
-- statement:
--   Let $m,\gamma$ be real parameters in the static isotropic perturbation with $U=m/r$. Its potential has vanishing spatial Laplacian on $r>0$. The axis curvature component is $R^{(1)}_{11}(t,a,0,0)=2(1-\gamma)m/a^3$ for $a>0$. The full component calculation gives
--   $$
--   m\ne 0 \;\Longrightarrow\; \bigl(R^{(1)}=0\text{ on }r>0\bigr)\ \Longleftrightarrow\ \gamma=1.
--   $$
--   At $m=0$ the vacuum condition holds for every $\gamma$. This specifies the vacuum member of the family.
-- source:
--   ATLAS Light Bending, source commit fe20d90a3bdc99e0e2e3745b5f08c0580272c0e9, demos/weak_field_light_bending/Solution.lean, line 51. Physical context: C. M. Will, The Confrontation between General Relativity and Experiment, Living Reviews in Relativity 17, 4 (2014), section on the deflection of light, https://doi.org/10.12942/lrr-2014-4.

import Definitions.hex_42.hex_0e.Def_AtlasLightBending_Ray

open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem AtlasLightBending.vacuum_iff_gamma_one :
  ∀ m γ : ℝ,
    (∀ x ∈ Omega, pd 0 (pot m) x = 0 ∧ ∀ i : Fin 4, i ≠ 0 → pd i (pot m) x = -m * x i / rad x ^ 3) ∧
    (∀ x ∈ Omega, ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pd j (pd i (pot m)) x = m * (3 * x i * x j / rad x ^ 5 - (if i = j then 1 else 0) / rad x ^ 3)) ∧
    (∀ x ∈ Omega, pd 1 (pd 1 (pot m)) x + pd 2 (pd 2 (pot m)) x + pd 3 (pd 3 (pot m)) x = 0) ∧
    (∀ x ∈ Omega,
      ric1 m γ 0 0 x = -(pd 1 (pd 1 (pot m)) x + pd 2 (pd 2 (pot m)) x + pd 3 (pd 3 (pot m)) x) ∧
      (∀ i : Fin 4, i ≠ 0 → ric1 m γ 0 i x = 0 ∧ ric1 m γ i 0 x = 0) ∧
      (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
        ric1 m γ i j x = (1 - γ) * pd j (pd i (pot m)) x - γ * (if i = j then 1 else 0) *
          (pd 1 (pd 1 (pot m)) x + pd 2 (pd 2 (pot m)) x + pd 3 (pd 3 (pot m)) x))) ∧
    (∀ t a : ℝ, 0 < a → ric1 m γ 1 1 ![t, a, 0, 0] = 2 * (1 - γ) * m / a ^ 3) ∧
    (m = 0 → LinearVacuum m γ) ∧
    (m ≠ 0 → (LinearVacuum m γ ↔ γ = 1)) := by sorry
