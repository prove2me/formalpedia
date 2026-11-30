-- Prove2me | Theorems.hex_a2.hex_b2.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_mono_trace
-- name    : MetricSelfDualCompletion.Completion.Host.AG.ag_mono_trace
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:30:03.77913+00:00
-- url     : https://prove2.me/theorems/a2b2ae52-2a18-5b51-998c-a188dd74b61b
-- title:
--   Trace Gram matrix $\mathrm{Tr}(m_am_b)=\prod_r J_{a_rb_r}$ on the tower
-- statement:
--   Trace Gram matrix of the standard monomials of the second Garcia–Stichtenoth tower over $\mathbb F_{256}$, $q=16$.
--
--   Let $F_h=\mathbb F_{256}(x_0,\dots,x_h)$ be the height-$h$ tower field, with $x_{i+1}^{16}+x_{i+1}=x_i^{16}/(x_i^{15}+1)$. It is a separable extension of $\mathbb F_{256}(x_0)$ of degree $16^h$. For $a\in\{0,\dots,15\}^h$, let $m_a=\prod_{r=1}^{h}x_r^{a_r}$. Write $\mathrm{Tr}=\mathrm{Tr}_{F_h/\mathbb F_{256}(x_0)}$. Then for all $a,b$,
--   $$\mathrm{Tr}(m_a\,m_b)=\prod_{r=1}^{h}J_{a_rb_r},\qquad J_{ij}=[i+j=15]+[i+j=30].$$
--
--   The reason is that the conjugates of $x_r$ over $F_{r-1}$ are $x_r+\beta$ with $\beta\in\mathbb F_{16}$, and $\sum_{\beta\in\mathbb F_{16}}(y+\beta)^k=[k=15]+[k=30]$ for $k\le 30$. So the trace of a monomial factors level by level into constants.
--
--   The Gram matrix $J^{\otimes h}$ is invertible (with inverse $J'^{\otimes h}$, $J'_{ij}=[i+j=15]+[i=j=0]$). Hence the monomials form a basis of $F_h/\mathbb F_{256}(x_0)$, and the coordinates of any element are explicit trace expressions. This is the basis used to expand $f^{Q^*}$ in the generation step for the explicit AG codes.
--
--   **Formalization Note.** `agMono h a` is $m_a$ with $a_r$ the exponent of $x_{r+1}$, and the trace is `Algebra.trace (RatFunc F256) (SourceField h)`.
-- source:
--   Garcia–Stichtenoth, J. Number Theory 61 (1996) 248–273, second tower (Artin–Schreier steps x_{i+1}^q+x_{i+1}=x_i^q/(x_i^{q-1}+1), q=16); trace via conjugates x+β, β∈F_q

import Mathlib
import Definitions.hex_6f.hex_81.Def_MetricSelfDualCompletion_Completion_Host_AGModel

namespace MetricSelfDualCompletion.Completion.Host.AG

open QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth

theorem ag_mono_trace (h : ℕ) (a b : Fin h → Fin 16) :
    Algebra.trace (RatFunc F256) (SourceField h) (agMono h a * agMono h b) =
      ∏ r, (((if (a r : ℕ) + (b r : ℕ) = 15 then 1 else 0) +
          (if (a r : ℕ) + (b r : ℕ) = 30 then 1 else 0) : RatFunc F256)) := by sorry

end MetricSelfDualCompletion.Completion.Host.AG
