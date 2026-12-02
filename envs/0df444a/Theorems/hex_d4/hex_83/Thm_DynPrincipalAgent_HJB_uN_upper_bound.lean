-- Prove2me | Theorems.hex_d4.hex_83.Thm_DynPrincipalAgent_HJB_uN_upper_bound
-- name    : DynPrincipalAgent.HJB.uN_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:56:32.255978+00:00
-- url     : https://prove2.me/theorems/d4834f5b-4f84-519c-bb1d-0e6868f2e7e4
-- title:
--   Thm. 5.1: $u_{n+1}(\theta;t,x)\le C_n\sqrt{T-t}\,(1+(\overline L^\theta_t-x+T-t-x)^{1/2})$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, and let $u_n$, $\bar u_n$ be the value functions with at most $n$ quittings (5.1):
--   $$u_n(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\theta,Z}\Big[\int_t^{\tau}\big[I^h(\theta;s,Z_s)-\eta_s\big]ds+\bar u_{n-1}(\tau)\mathbf 1_{\{\tau<T\}}\Big],\qquad \bar u_n(t)=\sup_{\theta}u_n(\theta;t,R^\theta_t)-c^P_t,$$
--   with $\bar u_0=u_0$ of (3.7) and $\tau=\tau^{\theta;t,x,\eta,Z}$ the quitting time. For every $n\ge0$ there is a constant $C_n>0$, depending only on $n$, $T$, $C_0$ and $\Lambda_0$, such that for every type $\theta$, every $t\in[0,T)$ and every $x\le\overline L^\theta_t$,
--   $$u_{n+1}(\theta;t,x)\le C_n\sqrt{T-t}\,\Big(1+\big(\overline L^\theta_t-x+T-t-x\big)^{1/2}\Big).$$
--
--   In particular $\limsup_{t\uparrow T}u_{n+1}(\theta;t,x)\le0$ for fixed $x<0$. This is the upper half of the boundary condition $u_n(\theta;T-,x)=0$ in (5.4) of Theorem 5.1 (iv), for every number of quittings. The proof is by induction on $n$: each step shows $\bar u_n(s)\le D_n\sqrt{T-s}$ on $[0,T)$.
--
--   **Formalization Note** $u_{n+1}$ is `uN (n+1)` $=$ `uWith ubarN n`, the supremum of the recorded values (with $\sup\emptyset=0$). The supremum over types in $\bar u_n$ is `iSup`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Theorem 5.1 (iv), boundary condition u_n(θ;T−,x) = 0 in (5.4), p. 28 ("By the same arguments as in the previous section"), following the proof of Proposition 4.4 on p. 25; u_n, ū_n from (5.1), p. 27.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem uN_upper_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    M.A31 → ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t x : ℝ), 0 ≤ t → t < M.T →
      x ≤ M.Lbar θ t →
      M.uN S (n + 1) θ t x ≤ C * Real.sqrt ((M.T : ℝ) - t) *
        (1 + Real.sqrt (M.Lbar θ t - x + ((M.T : ℝ) - t - x))) := by sorry
end DynPrincipalAgent.HJB
