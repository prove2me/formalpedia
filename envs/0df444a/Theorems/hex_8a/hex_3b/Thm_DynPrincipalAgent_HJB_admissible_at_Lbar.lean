-- Prove2me | Theorems.hex_8a.hex_3b.Thm_DynPrincipalAgent_HJB_admissible_at_Lbar
-- name    : DynPrincipalAgent.HJB.admissible_at_Lbar
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:11:29.577327+00:00
-- url     : https://prove2.me/theorems/8a3b3ac5-2d14-5dcd-81d4-8ab3b9b7c187
-- title:
--   At the upper barrier the only admissible contract is $(C_0,0)$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$ and a time $t<T$, and recall the upper barrier $\overline L^\theta_t=\int_t^Tf(\theta;s,C_0)\,ds$ of (2.17). Recall also that $\mathcal A^\theta_{t,x}$ ((2.15)) is the set of pairs $(\eta,Z)$ with
--   1. $\eta$ an admissible payment process bounded above by $C_0$;
--   2. $Z$ an admissible BMO sensitivity process;
--   3. the forward promised-utility process
--   $$\mathcal X_s=x-\int_t^s\big[f(\theta;r,\eta_r)+H(\theta;r,Z_r)\big]dr+\int_t^sZ_r\,dB_r$$
--   satisfying $\mathcal X_T=0$.
--
--   At the upper barrier $x=\overline L^\theta_t$ this set is a singleton:
--   $$\mathcal A^\theta_{t,\overline L^\theta_t}=\{(C_0,0)\}.$$
--   That is, for every $(\eta,Z)\in\mathcal A^\theta_{t,\overline L^\theta_t}$,
--   $$\eta_r=C_0\quad\text{and}\quad Z_r=0\qquad\text{for }dr\otimes d\mathbb P\text{-a.e. }(r,\omega)\in[t,T]\times\Omega .$$
--
--   This is the fact used in the proofs of Propositions 4.2 (ii) and 4.4 to obtain the boundary condition $u_1(\theta;t,\overline L^\theta_t)=-C_0(T-t)$ of the principal's value function: promising the maximal utility $\overline L^\theta_t$ forces the principal to pay the maximal wage $C_0$ and leaves the agent no incentive to exert effort.
--
--   **Formalization Note** The conclusion is stated as: $\mathbb P$-almost surely, for Lebesgue-a.e. $r\in[t,T]$; processes are indexed by $\mathbb R_{\ge0}$ and evaluated at $r^+$ (`Real.toNNReal`).
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4, proof of Proposition 4.4 (p. 25): "Since A^θ_{t,L̄^θ_t} = {(C0, 0)}, the equality u1(θ; t, L̄^θ_t) = −C0(T − t) is obvious"; definitions (2.14)–(2.17), pp. 9–10.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem admissible_at_Lbar {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type}
    [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0) (ht : t < M.T) (η Z : ℝ≥0 → Ω → ℝ)
    (hA : M.InA S θ t (M.Lbar θ t) η Z) :
    ∀ᵐ ω ∂S.P, ∀ᵐ r ∂(volume.restrict (Icc (t : ℝ) M.T)),
      η r.toNNReal ω = M.C₀ ∧ Z r.toNNReal ω = 0 := by sorry
end DynPrincipalAgent.HJB
