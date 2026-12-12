-- Prove2me | Theorems.hex_9e.hex_9c.Thm_ScalablePassiveQRAM_Device_root_energy_per_query
-- name    : ScalablePassiveQRAM.Device.root_energy_per_query
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:13.607762+00:00
-- url     : https://prove2.me/theorems/9e9c01d2-0a55-5131-9cbd-c8a65b0d328f
-- title:
--   Corollary 9: root energy per query
-- statement:
--   Corollary 9 (quantum boundary energy per query), with the explicit coefficient obtained from its proof.
--
--   Fix $n\ge1$, a coupling scale $\Omega\ge0$, an on-site gap $\Delta\ge 0$ and a database $D$. Consider one query realized by the root operations of the energy interface: $n+1$ swaps between external and device ports, the preparation of the input root carrier, free evolution, $n+1$ swaps back, and the resets of the input and output root carriers. For every density operator $\rho$ on external ports $\otimes$ device ports $\otimes$ auxiliaries,
--
--   1. the sum of the absolute changes of the expected device energy $\operatorname{tr}(K_D\,\rho_{\rm dev})$ caused by the root operations is at most $\sum_i 2\|K_{\rm touch}(S_i)\|$, where $K_{\rm touch}(S)$ collects the interaction and pinning terms of $K_D$ that touch the support $S$ of the operation;
--   2. this budget is at most $(4n+13)(4\Delta+8J_*)$;
--   3. free evolution under $K_D$ for any time $t$ conserves the expected device energy.
--
--   $$\sum_i |\Delta E_i| \le \sum_i 2\|K_{\rm touch}(S_i)\| \le (4n+13)(4\Delta + 8J_*).$$
--
--   This gives the $O(n(\Delta+J_*))=O(\log N)$ energy per query of Main Result 1.
--
--   **Formalization Note** Operator norms are Euclidean spectral norms. The total support size of the root operations is $4n+13$; each touched qubit contributes at most $2\Delta$ of pinning and at most four couplings of size $J_*$.
-- source:
--   Jain, Dalzell, Hann, Scalable Passive QRAM, STOC 2027 submission #129, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/129.pdf, Corollary 9 and its proof, p.30

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance root_energy_per_queryDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance root_energy_per_queryDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem root_energy_per_query (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 ≤ Ω) (hΔ : 0 ≤ Δ)
    (D : Database n) (ρ : Op (EnergyBasis n)) (hρ : WildeQIT.IsDensityOperator ρ) :
    boundaryCost n Ω Δ D ρ ≤ touchBudget n Ω Δ D ∧
    touchBudget n Ω Δ D ≤ (4*n+13)*(4*Δ+8*jStar n Ω) ∧
    ∀ t : ℝ, expectedEnergy n Ω Δ D
      (extend (conjugate (evolve (sectorHamiltonian n Ω Δ D) t)) ρ) =
        expectedEnergy n Ω Δ D ρ := by sorry

end ScalablePassiveQRAM.Device
