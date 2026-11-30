-- Prove2me | Theorems.hex_59.hex_7c.Thm_RandomDimReduction_Channel_HookContent_hookContent_uniform
-- name    : RandomDimReduction.Channel.HookContent.hookContent_uniform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:44:26.868149+00:00
-- url     : https://prove2.me/theorems/597ce5cf-d333-5554-a467-cc3408a28fe1
-- title:
--   Exact uniformity of the finite hook-content tableau sampler
-- statement:
--   Let $\nu$ be a nonempty Young diagram, let $b\ge1$ be an alphabet bound at least the height of $\nu$, and choose a fixed square grid with $B\ge|\nu|$. Let $\mathcal C_{\nu,b}$ be the content tabloids with independent cell intervals $1+i-j\le C(i,j)\le b$, and let $\mathrm{SSYT}_{\nu,b}$ be the semistandard tableaux with labels $0,\ldots,b-1$. Write $T(C)$ for the tableau output of the actual finite forward algorithm HC. Then, for every complex-valued function $f$ on these tableaux,
--
--   $$\frac1{|\mathcal C_{\nu,b}|}\sum_{C\in\mathcal C_{\nu,b}}f(T(C))=\frac1{|\mathrm{SSYT}_{\nu,b}|}\sum_{T\in\mathrm{SSYT}_{\nu,b}}f(T).$$
--
--   Thus uniform independent content entries produce an exactly uniform bounded semistandard tableau. This supplies the uniform tableau law needed to prepare a maximally mixed Weyl register in the dimension-reduction implementation.
-- source:
--   Krattenthaler, Another involution principle-free bijective proof of Stanley’s hook-content formula, JCTA 88 (1999), arXiv:math/9807068, hook-content formula and Algorithms HC/HC*, preprint pp. 4–5 and their inverse proof; uniform-sampling consequence used to realize Lowe–Tan, STOC 2027 submission #994, §5.2, Algorithm 5.2, step 4.

import Definitions.hex_8a.hex_1e.Def_RDR_HookContent_Forward
open RandomDimReduction.Channel RandomDimReduction.Channel.HookContent

theorem RandomDimReduction.Channel.HookContent.hookContent_uniform {nu : YoungDiagram} {B b : ℕ} (hB : nu.cells.card ≤ B)
    (hb : 1 ≤ b) (hheight : nu.colLen 0 ≤ b) (hn : 0 < nu.cells.card)
    (f : BoundedSemistandard nu b → ℂ) :
    (Fintype.card (ContentTabloid nu b) : ℂ)⁻¹*(∑ C : ContentTabloid nu b,f (forward hB C).1)=
      (Fintype.card (BoundedSemistandard nu b) : ℂ)⁻¹*(∑ T : BoundedSemistandard nu b,f T) := by sorry
