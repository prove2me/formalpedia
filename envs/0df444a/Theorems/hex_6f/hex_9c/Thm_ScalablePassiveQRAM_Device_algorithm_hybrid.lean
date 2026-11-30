-- Prove2me | Theorems.hex_6f.hex_9c.Thm_ScalablePassiveQRAM_Device_algorithm_hybrid
-- name    : ScalablePassiveQRAM.Device.algorithm_hybrid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:05.100697+00:00
-- url     : https://prove2.me/theorems/6f9c628c-b973-54d7-9151-5af77c233c3d
-- title:
--   Hybrid argument for repeated queries with a retained device
-- statement:
--   Hybrid argument for repeated queries with a retained device.
--
--   Let an algorithm make $m$ queries with arbitrary channels $\mathcal B_0,\dots,\mathcal B_m$ on its own registers (address, bus, workspace) in between. Each physical query is a fixed channel $\mathcal Q$ acting on the logical address and bus together with a retained device register $r$; the device starts in $\xi_0$. Let $\xi_1,\xi_2,\dots$ be density operators on $r$ and suppose that for each $k<m$, every finite reference $R$ and every density operator $\eta$ on $R\otimes$(address, bus),
--
--   $$\big\|(\mathrm{id}_R\otimes\mathcal Q)(\eta\otimes\xi_k)-(\mathrm{id}_R\otimes\mathcal U_D)(\eta)\otimes\xi_{k+1}\big\|_1\le\varepsilon_k ,$$
--
--   where $\mathcal U_D$ is the ideal query. Then
--
--   $$\big\|\mathcal A^{\rm phys}-[\eta\mapsto\mathcal A^{\rm ideal}(\eta)\otimes\xi_m]\big\|_\diamond\le\min\Big\{2,\sum_{k<m}\varepsilon_k\Big\},$$
--
--   and the same bound holds for the channel obtained by tracing out the device. This is the $m$-hybrid step in the proofs of Theorem 8 and Corollary 10 (pp.30–31): later physical queries and channels cannot increase the trace norm.
--
--   **Formalization Note** Diamond distances are the unhalved supremum over all finite references and density operators, applied to the explicit maps.
-- source:
--   Jain, Dalzell, Hann, Scalable Passive QRAM, STOC 2027 submission #129, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/129.pdf, proofs of Theorem 8 and Corollary 10 (hybrid argument), pp.30-31

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance algorithm_hybridDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance algorithm_hybridDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

/-- Hybrid argument for algorithms that interleave arbitrary channels on their own registers with
queries `Q` acting on the logical registers and a retained device `r`. If, for every `k < m`, one
physical query applied to (any state) ⊗ `ξ k` is `ε k`-close in trace norm to the ideal query on
the state tensored with `ξ (k+1)`, then the whole algorithm is `∑ ε k`-close (capped at 2), both
with the device retained and after tracing it out. -/
theorem algorithm_hybrid {n w m : ℕ} {r : Type} [Fintype r] [DecidableEq r]
    (A : Algorithm n w m) (D : Database n) (Q : Map (Logical n × r) (Logical n × r))
    (hQ : ∃ N : WildeQIT.QChannel (Logical n × r) (Logical n × r), ∀ X, Q X = N.apply X)
    (ξ : ℕ → Op r) (hξ : ∀ k ≤ m, WildeQIT.IsDensityOperator (ξ k)) (ε : ℕ → ℝ)
    (hε : ∀ k < m, ∀ (R : Type) [Fintype R] [DecidableEq R] (η : Op (R × Logical n)),
      WildeQIT.IsDensityOperator η →
      WildeQIT.traceNorm (extend Q (Matrix.of fun (i j : R × (Logical n × r)) =>
          η (i.1, i.2.1) (j.1, j.2.1) * ξ k i.2.2 j.2.2) -
        Matrix.of fun (i j : R × (Logical n × r)) =>
          extend (idealQuery n D) η (i.1, i.2.1) (j.1, j.2.1) * ξ (k+1) i.2.2 j.2.2) ≤
          ε k) :
    diamondDist (runAlgorithm A (queryLift n w Q) (ξ 0))
        (fun X => tensor (idealAlgorithm A D X) (ξ m)) ≤ min 2 (∑ k ∈ Finset.range m, ε k) ∧
    diamondDist (fun X => WildeQIT.partialTraceRight (runAlgorithm A (queryLift n w Q) (ξ 0) X))
        (idealAlgorithm A D) ≤ min 2 (∑ k ∈ Finset.range m, ε k) := by sorry

end ScalablePassiveQRAM.Device
