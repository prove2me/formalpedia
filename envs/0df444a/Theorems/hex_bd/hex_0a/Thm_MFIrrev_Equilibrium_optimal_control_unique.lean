-- Prove2me | Theorems.hex_bd.hex_0a.Thm_MFIrrev_Equilibrium_optimal_control_unique
-- name    : MFIrrev.Equilibrium.optimal_control_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:57:35.71016+00:00
-- url     : https://prove2.me/theorems/bd0a535b-c708-54f7-a45e-73671793d798
-- title:
--   Uniqueness of the optimal investment control (strict concavity of $J$)
-- statement:
--   Assume the model of §2 with $\rho>0$ and $c>0$, fix an initial state $(x,i)$ with $x>0$ and prices given by any $Q$. If $I$ and $I'$ are both admissible controls in $\mathcal A$ of (2.5) and both maximize the net profit $J_{(x,i)}(\cdot,Q)$ of (2.6) over $\mathcal A$, then they are indistinguishable under $\mathbb P_{(x,i)}$:
--   $$\mathbb P_{(x,i)}\big(I_t=I'_t\ \text{for all } t\ge0\big)=1.$$
--
--   This is the uniqueness of the optimal control asserted in Theorem 2.4 / Theorem 4.1 ("$(I^\star(Q^\star),Q^\star)$ is the unique stationary mean-field equilibrium"), which the paper does not argue separately. It holds because $J$ is strictly concave in $e^{I}$: writing $X^I=Ye^{I}$ with $Y$ the uncontrolled capacity, the revenue term and the investment cost (2.3) are linear in $e^{I}$, while the running cost $-c\,Y^2e^{2I}$ is strictly concave.
--
--   **Formalization Note.** Regimes are `Fin 2`; $\mathbb P_{(x,i)}$ is `Pcond P S i`, the measure conditioned on $\varepsilon_0=i$; admissibility and $J$ are those of the model definition.
-- source:
--   Aïd, Basei & Ferrari, A Stationary Mean-Field Equilibrium Model of Irreversible Investment in a Two-Regime Economy, arXiv:2305.00541v1, p. 7, Theorem 2.4 and p. 23, Theorem 4.1 (uniqueness of the equilibrium, including the control); (2.3)–(2.6), pp. 6–7

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium

theorem optimal_control_unique (m : Params) (hρ : 0 < m.ρ) (hc : 0 < m.c)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (Q : Fin 2 → ℝ) (I I' : ℝ≥0 → Ω → ℝ)
    (hI : IsAdmissible m P S x i I) (hI' : IsAdmissible m P S x i I')
    (hopt : ∀ I'', IsAdmissible m P S x i I'' → J m P S x i Q I'' ≤ J m P S x i Q I)
    (hopt' : ∀ I'', IsAdmissible m P S x i I'' → J m P S x i Q I'' ≤ J m P S x i Q I') :
    ∀ᵐ ω ∂(Pcond P S i), ∀ t, I t ω = I' t ω := by sorry

end MFIrrev.Equilibrium
