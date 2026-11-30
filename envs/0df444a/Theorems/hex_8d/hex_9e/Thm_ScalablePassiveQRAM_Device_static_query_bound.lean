-- Prove2me | Theorems.hex_8d.hex_9e.Thm_ScalablePassiveQRAM_Device_static_query_bound
-- name    : ScalablePassiveQRAM.Device.static_query_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:15:35.915339+00:00
-- url     : https://prove2.me/theorems/8d9ecc5d-7e19-5a6f-8b95-5f662ec077d5
-- title:
--   Corollary 10, bound (74): repeated queries with static imprecision (general $\Omega$)
-- statement:
--   Corollary 10 (repeated queries with static imprecision), first bound (74), for an arbitrary coupling scale.
--
--   Fix $n\ge1$, $\Omega>0$, any on-site energy $\Delta$, a database $D$, and a family of Hermitian static error terms $E_\alpha$ with arbitrary supports $S_\alpha$ (which may include the root address record, the physical ports and the memory) and norms $\|E_\alpha\|\le\delta_\alpha$. The device starts with vacant auxiliaries and memory $|D\rangle$; each query uses the recorded address interface (47)–(48), evolves for $\tau=\pi/\Omega$ under $\tilde K=K+\sum_\alpha E_\alpha$ and resets the root carriers. Let
--
--   $$W=\max_x\sum_{\alpha:\,S_\alpha\cap F_x^+\neq\emptyset}\delta_\alpha,\qquad F_x^+=F_x\cup P_{AB}\cup\{R_1,\dots,R_n,M_x\}.$$
--
--   Then for every algorithm making $m\ge 1$ queries with arbitrary channels on its own registers in between, the induced channel (after tracing out the device) satisfies
--
--   $$\epsilon_m=\big\|\mathcal A^{\rm phys}_{m,D}-\mathcal A^{\rm ideal}_{m,D}\big\|_\diamond\le\min\{2,\ 2m(m+1)\tau W\}.$$
--
--   The bound only involves error weight meeting one branch, never the whole $\Theta(N)$ device.
--
--   **Formalization Note** The diamond distance is the unhalved rectangular supremum over all finite references and density operators, applied to the explicit physical maps.
-- source:
--   Jain, Dalzell, Hann, Scalable Passive QRAM, STOC 2027 submission #129, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/129.pdf, Corollary 10 (74) and its proof, pp.30-31

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance static_query_boundDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance static_query_boundDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem static_query_bound (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω)
    (E : StaticErrors n) (D : Database n) (m w : ℕ) (hm : 1 ≤ m) (A : Algorithm n w m) :
    staticError A E Ω Δ D ≤ min 2 (2*m*(m+1)*(Real.pi/Ω)*branchWeight E) := by sorry

end ScalablePassiveQRAM.Device
