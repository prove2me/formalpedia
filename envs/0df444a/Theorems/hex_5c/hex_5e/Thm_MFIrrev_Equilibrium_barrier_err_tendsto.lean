-- Prove2me | Theorems.hex_5c.hex_5e.Thm_MFIrrev_Equilibrium_barrier_err_tendsto
-- name    : MFIrrev.Equilibrium.barrier_err_tendsto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:39:25.630743+00:00
-- url     : https://prove2.me/theorems/5c5ecb2d-e942-5a32-af12-a64bc35ff126
-- title:
--   Vanishing control-error term for the reflection policy
-- statement:
--   Let $I^\star=I^{a}$ be the reflection policy at the barriers $a_1,a_2>0$ (the `barrier` control), started from capacity $x>0$, and let $X^\star=X^{I^\star}$ and $Y$ be the controlled and uncontrolled capacities. Assume $\delta>0$ and $\rho>0$. Fix $T\ge0$, a regime $i$ and $B=\{\varepsilon_0=i\}$, and write $t_k=kT/N$. Then
--
--   $$\lim_{N\to\infty}\sum_{k=0}^{N-1}E\Big[\mathbf 1_B\,e^{-\rho t_{k+1}}\,Y_{t_{k+1}}\big(e^{I^\star_{t_{k+1}}}-e^{I^\star_{t_k}}\big)\,\big(X^\star_{t_{k+1}}-a_{\varepsilon_{t_{k+1}}}\big)^+\Big]=0 .$$
--
--   The sum is the control-error term in the discrete lower bound of the verification theorem. It weights each increment of $e^{I^\star}$ by how far the state lies above the barrier at the right end of the grid cell. For the reflection policy, which increases only while $X^\star$ sits on the barrier, the term vanishes in the limit, so the discrete lower bound becomes the equality $J(I^\star)=w$ of Proposition 4.1.
--
--   **Formalization Note** Grid points are `T * k / N` in $\mathbb R_{\ge0}$, and expectations are Bochner integrals with respect to $P$ with the indicator of $B$ written as an `if`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1, pp. 26–27: the Itô–Meyer term ∫ e^{-ρt} w_y(X^⋆_t, ε_t) X^⋆_t ∘ dI^⋆_t equals κ∫e^{-ρt}X^⋆_t∘dI^⋆_t because I^⋆ increases only when X^⋆_t = a_{ε_t} (Skorokhod reflection); time-discretised version

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem barrier_err_tendsto (m : Params) (hδ : 0 < m.δ) (hρ : 0 < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (x : ℝ) (hx : 0 < x) (i : Fin 2) (T : ℝ≥0) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (barrier m S a x (T * (k + 1) / N) ω) - Real.exp (barrier m S a x (T * k / N) ω)) *
          max (X m S x (barrier m S a x) (T * (k + 1) / N) ω - a (S.ε (T * (k + 1) / N) ω)) 0) ∂P)
      atTop (𝓝 0) := by sorry
end MFIrrev.Equilibrium
