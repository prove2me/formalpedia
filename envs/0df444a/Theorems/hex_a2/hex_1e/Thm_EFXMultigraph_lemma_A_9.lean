-- Prove2me | Theorems.hex_a2.hex_1e.Thm_EFXMultigraph_lemma_A_9
-- name    : EFXMultigraph.lemma_A_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:57.616801+00:00
-- url     : https://prove2.me/theorems/a21ee715-ec85-55bb-93de-f06ce37e9d79
-- title:
--   Lemma A.9 — for cancelable v, S_1 \ x ≻ T_1 \ y forces x ≺ y under the stated partition ordering
-- statement:
--   Lemma A.9 (arXiv:2606.18665v1, p. 33). Let $v$ be cancelable and $(S_1,S_2)$, $(T_1,T_2)$ partitions of the same set with $T_1\succeq S_1\succeq S_2\succeq T_2$ and $|v(S_1)-v(S_2)|<|v(T_1)-v(T_2)|$. If $x\in S_1$, $y\in T_1$ and $S_1\setminus x\succ T_1\setminus y$, then $x\prec y$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2606.18665v1, Lemma A.9, p. 33 (PDF 33)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma A.9 (arXiv:2606.18665v1, p. 33). Let `v` be cancelable and let `(S_1, S_2)` and
`(T_1, T_2)` be two partitions of the same set of goods with `T_1 ⪰ S_1 ⪰ S_2 ⪰ T_2` and
`|v(S_1) − v(S_2)| < |v(T_1) − v(T_2)|`. If `x ∈ S_1`, `y ∈ T_1` and `S_1 \ x ≻ T_1 \ y`, then
`x ≺ y`. -/
theorem lemma_A_9 {m : ℕ} (v : Finset (Fin m) → ℝ) (hnn : IsNonnegValuation v)
    (hmono : IsMonotoneValuation v) (hcanc : IsCancelable v) (S₁ S₂ T₁ T₂ : Finset (Fin m))
    (hS : Disjoint S₁ S₂) (hT : Disjoint T₁ T₂) (hsame : S₁ ∪ S₂ = T₁ ∪ T₂)
    (h1 : v S₁ ≤ v T₁) (h2 : v S₂ ≤ v S₁) (h3 : v T₂ ≤ v S₂)
    (hbal : |v S₁ - v S₂| < |v T₁ - v T₂|) (x y : Fin m) (hx : x ∈ S₁) (hy : y ∈ T₁)
    (hxy : v (T₁.erase y) < v (S₁.erase x)) :
    v {x} < v {y} := by sorry

end EFXMultigraph
