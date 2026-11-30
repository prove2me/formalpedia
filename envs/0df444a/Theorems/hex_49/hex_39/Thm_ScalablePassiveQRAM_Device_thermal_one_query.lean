-- Prove2me | Theorems.hex_49.hex_39.Thm_ScalablePassiveQRAM_Device_thermal_one_query
-- name    : ScalablePassiveQRAM.Device.thermal_one_query
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:26.541844+00:00
-- url     : https://prove2.me/theorems/4939aea1-3b6c-590c-ab75-eef6056cc886
-- title:
--   One thermal query is $4\sqrt{\delta}$-close to the ideal query
-- statement:
--   Let $n\ge1$, $\Omega>0$, and assume the effective gap $g=\Delta-\kappa$ is positive, where $\kappa$ is the maximal incident coupling weight of an auxiliary qubit (Eq. (63)). Let $F_n=10n^2+14n+12$ be the footprint size and $\rho_{\beta,D}$ the thermal auxiliary marginal (Eq. (61)). Put $\delta=F_n e^{-\beta g}$.
--
--   For every finite reference system $R$ and every density operator $\eta$ on $R\otimes(\text{address}\otimes\text{bus})$,
--
--   $$\bigl\|(\mathrm{id}_R\otimes\mathcal C_D)(\eta\otimes\rho_{\beta,D})-\bigl((\mathrm{id}_R\otimes\mathcal U_D)(\eta)\bigr)\otimes\rho_{\beta,D}\bigr\|_1\le 4\sqrt{\delta},$$
--
--   where $\mathcal C_D$ is one physical query (Eq. (62)), $\mathcal U_D$ is the ideal query $|x,b\rangle\mapsto|x,b\oplus D_x\rangle$, and $\|\cdot\|_1$ is the (unhalved) trace norm.
--
--   This is the one-query estimate (70) in the proof of Theorem 8; summing it over $m$ queries with the hybrid argument gives the bound (64).
--
--   **Formalization Note** The left side is written with the platform's `extend` (blockwise extension by the reference) and explicit tensor products; the bound holds for every real $\beta$.
-- source:
--   Siddhartha Jain, Alexander Dalzell, Connor Hann, STOC 2027 submission #129 (October 2026), §4.2, proof of Theorem 8, Eqs. (66)–(70), pp. 29–30

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance thOneQDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance thOneQDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem thermal_one_query (n : ℕ) (hn : 1 ≤ n) (Ω Δ β : ℝ) (hΩ : 0 < Ω)
    (hg : 0 < Δ - kappa n Ω) (D : Database n) (R : Type) [Fintype R] [DecidableEq R]
    (η : Op (R × Logical n)) (hη : WildeQIT.IsDensityOperator η) :
    WildeQIT.traceNorm (extend (thermalQuery n Ω Δ D) (Matrix.of fun (i j : R × (Logical n × AuxBasis n)) =>
        η (i.1, i.2.1) (j.1, j.2.1) * thermalAux n Ω Δ β D i.2.2 j.2.2) -
      Matrix.of fun (i j : R × (Logical n × AuxBasis n)) =>
        extend (idealQuery n D) η (i.1, i.2.1) (j.1, j.2.1) * thermalAux n Ω Δ β D i.2.2 j.2.2) ≤
      4 * Real.sqrt (footprintSize n * Real.exp (-β * (Δ - kappa n Ω))) := by sorry

end ScalablePassiveQRAM.Device
