-- Prove2me | Theorems.hex_cf.hex_08.Thm_STOC2027BoolCSP_Approximation_sec2_expansion_value
-- name    : STOC2027BoolCSP.Approximation.sec2_expansion_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:03:07.503039+00:00
-- url     : https://prove2.me/theorems/cf08f525-8ebb-59e3-85ce-8b573f4e517a
-- title:
--   Conjunction expansion preserves values
-- statement:
--   Let $k\ge 1$ and let $I$ be a Boolean Max-$k$-CSP instance on variables $x_0,\dots,x_{n-1}$ with nonnegative rational weights: every constraint $c$ reads at most $k$ distinct variables and has weight $w_c\ge 0$. Let $C_0$ be its conjunction expansion (Section 2): each constraint $c$ with distinct variables $U_c$, $|U_c|=r\le k$, is replaced, for every accepting assignment $v\in\{0,1\}^r$ of $U_c$ and every completion $f\in\{0,1\}^{k-r}$, by the signed $k$-conjunction
--   $$x_{U_c}=v\ \wedge\ y_{c,v}=f$$
--   of weight $w_c$, where $y_{c,v}$ are $k-r$ fresh filler variables. The expansion lives on $n'\ge n$ variables, the first $n$ of which are $x_0,\dots,x_{n-1}$.
--
--   Then all weights of $C_0$ are nonnegative, and for every assignment $x'\in\{0,1\}^{n'}$,
--   $$\mathrm{val}_{C_0}(x')=\mathrm{val}_I\bigl(x'|_{\{0,\dots,n-1\}}\bigr).$$
--
--   This is the value-preservation property of the expansion used at the start of Section 7: optimizing over conjunction instances loses nothing, and any assignment of the expansion restricts to an assignment of $I$ with the same value.
--
--   **Formalization Note** The expansion is the computable function `expandInst k I` of the definition file `STOC2027BoolCSP_Approximation_Pipeline`; the restriction is `x ∘ Fin.castLE`.
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (Zheng-He-Xie), mission paper, Section 2, pp. 5-6 (conjunction expansion)

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline

namespace STOC2027BoolCSP.Approximation

/-- Section 2 (conjunction expansion), printed pp. 5–6: for a Boolean Max-`k`-CSP instance `I`
with nonnegative weights, the expanded conjunction instance has nonnegative weights, and every
assignment of its variables has the same value as its restriction to the original variables has
in `I`. -/
theorem sec2_expansion_value (k : ℕ) (I : Instance) (hI : I.IsMaxkCSP k) :
    (∀ c, 0 ≤ (expandInst k I).w c) ∧
    ∀ x : Fin (expandInst k I).n → Bool,
      (expandInst k I).val x = I.val (fun i => x (Fin.castLE (le_expandInst_n k I) i)) := by
  sorry

end STOC2027BoolCSP.Approximation
