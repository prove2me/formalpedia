-- Prove2me | Theorems.hex_6e.hex_7c.Thm_InfoCausalityGW_proposition_A3
-- name    : InfoCausalityGW.proposition_A3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:55.831551+00:00
-- url     : https://prove2.me/theorems/6e7cb7d2-4460-594d-9822-b8c11f0728fc
-- title:
--   Proposition A3 — measurement entropies (A9a)-(A9c)
-- statement:
--   Let $A,B$ be elementary boxworld systems and $C,M$ classical registers. For states on $A$, $AB$ and $CMB$:
--   $$H_+(A)=\min_xH(A_x),\quad H_+(B|A)=\min_x\sum_ap(a|x)\min_yH(B_y|A_x=a),\quad H_+(C|M,B)=\sum_mp(m)\min_yH(C|M=m,B_y),$$
--   (A9a)–(A9c), where $H(A_x)=H(p(\cdot|x))$; the optimal $y$ may depend on $x,a$ resp. on $m$. In the Lean statement the weights $p(a|x)$ and $p(m)$ (independent of $y$) are written inside the minimum over $y$, and zero-weight terms contribute $0$.
--
--   Differences from the source:
--   - encoding: min over x, y → ⨅ over the finite nonempty input types; H_+ defined as sInf over measurements (Fin N outcome sets); reason: a real infimum over a finite nonempty index is the minimum; the measurement sets are nonempty and bounded below by 0 on states
--   - encoding: p(a|x) min_y H(B_y | A_x = a) and p(m) min_y H(C | M = m, B_y) → ⨅_y (weight_y · H(…)) with weight_y = Σ_b p(a, b|x, y), resp. Σ_{c,b} ω_{c,m}(b|y); reason: the weights do not depend on y for non-signalling (resp. classical-boxworld) states, and are ≥ 0
--   - encoding: a Bell scenario with inputs [m] and outputs [d] → arbitrary finite types IA, IB, OA, OB, each nonempty (Nonempty instances); reason: [m], [d] with m, d ≥ 1; a scenario without inputs or outputs has no measurements; only these empty degenerate scenarios are excluded
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
-- source:
--   arXiv:2610.06604v1, Proposition A3, p. 15

import Mathlib
import Definitions.hex_1c.hex_f7.Def_InfoCausalityGW_Boxworld

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Proposition A3** (Measurement entropies; arXiv:2610.06604v1, p. 15). For elementary boxworld
systems `A`, `B` and classical registers `C`, `M`, for states on `A`, `AB` and `CMB`:
`H+(A) = min_x H(A_x)` (A9a), `H+(B | A) = min_x ∑_a p(a|x) min_y H(B_y | A_x = a)` (A9b),
`H+(C | M, B) = ∑_m p(m) min_y H(C | M = m, B_y)` (A9c). Terms with zero weight contribute `0`;
`p(a|x)` and `p(m)` do not depend on `y` and are written inside the minimum over `y`. -/
theorem proposition_A3 {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB] :
    (∀ ω ∈ ElemStates IA OA,
      Hplus (ElemStates IA OA) ω = ⨅ x : IA, FuchsVdGraaf.entropy fun a => ω (a, x)) ∧
    (∀ P : Behavior IA IB OA OB, IsNonSignaling P →
      HplusBgivenA P = ⨅ x : IA, ∑ a, ⨅ y : IB, (∑ b, P a b x y) *
        FuchsVdGraaf.entropy fun b => P a b x y / ∑ b', P a b' x y) ∧
    (∀ (C M : Type) [Fintype C] [Fintype M] (ω : C → M → OB × IB → ℝ),
      IsClassicalElemState ω →
      HplusCond (ElemStates IB OB) ω = ∑ m, ⨅ y : IB, (∑ c, ∑ b, ω c m (b, y)) *
        condEnt (fun t : C × OB => ω t.1 m (t.2, y) / ∑ c', ∑ b', ω c' m (b', y))
          (fun t => t.1) (fun t => t.2)) := by sorry

end InfoCausalityGW
