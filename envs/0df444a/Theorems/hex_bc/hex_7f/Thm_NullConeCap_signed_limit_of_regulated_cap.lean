-- Prove2me | Theorems.hex_bc.hex_7f.Thm_NullConeCap_signed_limit_of_regulated_cap
-- name    : NullConeCap.signed_limit_of_regulated_cap
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:23:25.61213+00:00
-- url     : https://prove2.me/theorems/bc7f6952-2916-4b7e-a574-9568c31dd9ec
-- title:
--   Signed physical-cut limit from a bounded recovering regulator
-- statement:
--   Let labels $i$ have cycle owners, with each finite cycle set $P$ inducing exactly the finite cut $I_P$ of labels it owns. Suppose $v_{a,i}\to v_i$ in norm along a proper regulator filter and $\|v_i\|^2\geq m>0$ for every label. At each parameter, assume the columns are pairwise orthogonal and finitely supported, with sum $s_a$. If the squared norms $\|s_a\|^2$ are eventually bounded and a continuous complex-linear map $X$ satisfies $\operatorname{Re}\langle s_a,Xs_a\rangle\to Z$, then the label set is finite and
--
--   $$
--   \operatorname{Re}\langle s_P,Xs_P\rangle\longrightarrow Z,\qquad s_P=\sum_{i\in I_P}v_i,
--   $$
--
--   along the directed complete-cycle cuts. This transfers the signed limit from one bounded reflected regulator to the physical cut.
-- source:
--   Original Prove2Me signed regulator result motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (5.38), https://arxiv.org/html/2611.34924v1#S5.E38.

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Filter
open scoped Topology

theorem NullConeCap.signed_limit_of_regulated_cap {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]  {F : Filter κ} [F.NeBot]
    {Cycle : Type*} (owner : ι → Cycle) (cut : Finset Cycle → Finset ι)
    (members : ∀ P i, i ∈ cut P ↔ owner i ∈ P)
    (column : κ → ι → E) (exactColumn : ι → E)
    (support : κ → Finset ι) (state : κ → E) (X : E →L[ℂ] E) (Z B m : ℝ)
    (hm : 0 < m) (floor : ∀ i, m ≤ ‖exactColumn i‖ ^ 2)
    (fixed : ∀ i, Tendsto (fun a => column a i) F (𝓝 (exactColumn i)))
    (bounded : ∀ᶠ a in F, ‖state a‖ ^ 2 ≤ B)
    (orth : ∀ a i j, i ≠ j → inner ℂ (column a i) (column a j) = 0)
    (outside : ∀ a i, i ∉ support a → column a i = 0)
    (assemble : ∀ a, state a = ∑ i ∈ support a, column a i)
    (geometry : Tendsto (fun a => (inner ℂ (state a) (X (state a))).re) F (𝓝 Z)) :
    Finite ι ∧ Tendsto (fun P => let v := ∑ i ∈ cut P, exactColumn i; (inner ℂ v (X v)).re) atTop (𝓝 Z) := by sorry
