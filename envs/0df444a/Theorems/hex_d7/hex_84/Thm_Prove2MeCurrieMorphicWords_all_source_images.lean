-- Prove2me | Theorems.hex_d7.hex_84.Thm_Prove2MeCurrieMorphicWords_all_source_images
-- name    : Prove2MeCurrieMorphicWords.all_source_images
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:39.325772+00:00
-- url     : https://prove2.me/theorems/d784dd26-8676-597a-baaf-43e48aa67b26
-- title:
--   Exact complexity and unattained exponent for every listed morphism
-- statement:
--   For all morphisms in the two journal and two preprint figures, the specified fixed-point image has 2n+1 distinct factors of length n for every n, and critical exponent 2+1/(λ²−1) with λ the root of X³−2X²+X−1 in (1,2). No factor with any positive period attains this exponent. [Original source](https://arxiv.org/abs/2507.09387v3) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/currie-conjecture-19/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/issues/148#issuecomment-7057873740)
-- source:
--   J. D. Currie, Words with factor complexity 2n+1 and minimal critical exponent, journal Conjecture 19, arXiv v3 Conjecture 1, https://arxiv.org/abs/2507.09387v3

import Definitions.hex_a5.hex_7e.Def_Prove2MeCurrieMorphicWords

open Prove2MeCurrieMorphicWords

open scoped BigOperators

theorem Prove2MeCurrieMorphicWords.all_source_images (lam : ℝ) (_hlam : 1<lam ∧ lam<2 ∧ lam^3-2*lam^2+lam-1=0) :
    (∀ h ∈ forwardImages, HasProperties h gamma 0 (2+1/(lam^2-1))) ∧
    (∀ h ∈ reverseImages, HasProperties h gammaReverse 2 (2+1/(lam^2-1))) := by sorry
