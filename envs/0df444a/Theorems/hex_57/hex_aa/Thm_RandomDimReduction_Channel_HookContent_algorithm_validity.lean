-- Prove2me | Theorems.hex_57.hex_aa.Thm_RandomDimReduction_Channel_HookContent_algorithm_validity
-- name    : RandomDimReduction.Channel.HookContent.algorithm_validity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:06:58.772185+00:00
-- url     : https://prove2.me/theorems/57aa4ae3-fab4-5690-abec-a7a418a90dda
-- title:
--   Forward hook-content validity and shifted-order conversion
-- statement:
--   Let a Young diagram be represented inside a fixed $B\times B$ grid. The forward hook-content algorithm processes cells in descending column order using the modified jeu-de-taquin slides and their associated hook updates. Write $(T,H)=\operatorname{HC}(C)$ and put $A(i,j)=T(i,j)+j-i$.
--
--   The shifted output $A$ is strictly increasing along rows and weakly increasing along columns. If the input content tabloid satisfies $1+i-j\le C(i,j)\le b$, then every present cell satisfies
--
--   $$1\le T(i,j)\le b,\qquad j+1-\nu_i\le H(i,j)\le \nu'_j-i-1.$$
--
--   The theorem also records the general conversion rule: any filling whose shift is strictly increasing along rows and weakly increasing along columns is weakly increasing along rows and strictly increasing along columns before the shift. These validity properties permit the actual finite algorithm to be used as a sampler of bounded semistandard tableaux.
-- source:
--   Krattenthaler, Another involution principle-free bijective proof of Stanley’s hook-content formula, JCTA 88 (1999), arXiv:math/9807068, Definition JT and Algorithm HC, preprint pp. 4–5 and forward-algorithm validity proof; supporting tableau sampler for Lowe–Tan, STOC 2027 submission #994, §5.2.

import Definitions.hex_1a.hex_6a.Def_RDR_HookContent_Core
open RandomDimReduction.Channel RandomDimReduction.Channel.HookContent

theorem RandomDimReduction.Channel.HookContent.algorithm_validity :
    (∀ (B : ℕ) (nu : YoungDiagram) (C : Filling B),
      RegionOrdered (processedRegion B nu 0) (shiftedFilling (algorithm (diagramHookGrid B nu) C).1)) ∧
    (∀ {B : ℕ} (nu : YoungDiagram) (C : Filling B) (b : ℕ),
      IsContentTabloid (diagramHookGrid B nu) b C → ∀ c : HookGrid B,
      (c.1.val,c.2.val) ∈ nu →
      1 ≤ (algorithm (diagramHookGrid B nu) C).1 c ∧ (algorithm (diagramHookGrid B nu) C).1 c ≤ (b : ℤ)) ∧
    (∀ {B : ℕ} (nu : YoungDiagram) (C : Filling B) (c : HookGrid B),
      (c.1.val,c.2.val) ∈ nu →
      (c.2.val : ℤ)+1-(nu.rowLen c.1.val : ℤ) ≤ (algorithm (diagramHookGrid B nu) C).2 c ∧
      (algorithm (diagramHookGrid B nu) C).2 c ≤ (nu.colLen c.2.val : ℤ)-(c.1.val : ℤ)-1) ∧
    (∀ {B : ℕ} (nu : YoungDiagram) (T : Filling B),
      RegionOrdered (processedRegion B nu 0) (shiftedFilling T) →
      ∀ (row a b : Fin B), a.val ≤ b.val → (row.val,b.val) ∈ nu → T (row,a) ≤ T (row,b)) ∧
    (∀ {B : ℕ} (nu : YoungDiagram) (T : Filling B),
      RegionOrdered (processedRegion B nu 0) (shiftedFilling T) →
      ∀ (a b : HookGrid B), (a.1.val,a.2.val) ∈ nu → (b.1.val,b.2.val) ∈ nu →
      a.2=b.2 → a.1.val < b.1.val → T a < T b) := by sorry
