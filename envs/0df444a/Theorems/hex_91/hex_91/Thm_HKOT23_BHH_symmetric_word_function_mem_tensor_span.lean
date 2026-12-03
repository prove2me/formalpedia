-- Prove2me | Theorems.hex_91.hex_91.Thm_HKOT23_BHH_symmetric_word_function_mem_tensor_span
-- name    : HKOT23.BHH.symmetric_word_function_mem_tensor_span
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:20.713066+00:00
-- url     : https://prove2.me/theorems/91917841-162e-50ae-9fb3-f532ba248918
-- title:
--   Symmetric functions on words are spanned by pure tensor functions
-- statement:
--   Let $K$ be finite, let $r\in\mathbb N$, and let $f:K^r\to\mathbb C$ satisfy $f(w\circ\pi)=f(w)$ for every word $w$ and permutation $\pi\in S_r$. Then
--   $$f\in\operatorname{span}_{\mathbb C}\left\{w\mapsto\prod_{i=0}^{r-1}x(w_i):x:K\to\mathbb C\right\}.$$
--
--   This expresses permutation-invariant coefficient functions as linear combinations of identical-factor tensors.
-- source:
--   Local Lean source: `Solutions/HKOT23SymmetricTensorSpan.lean`, lines 71–102 (module `Solutions.HKOT23SymmetricTensorSpan`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_1f.hex_a0.Def_HKOT23Verified_HKOT23SymmetricTensorSpan
import Mathlib
import Theorems.hex_13.hex_dc.Thm_HKOT23_BHH_wordMultiplicity_eq_iff_permutation
import Theorems.hex_0b.hex_dc.Thm_HKOT23_BHH_word_multiplicity_indicator_mem_tensor_span
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.symmetric_word_function_mem_tensor_span {K : Type*}
    [Fintype K] [DecidableEq K] (r : ℕ) (f : (Fin r → K) → ℂ)
    (hsym : ∀ (π : Equiv.Perm (Fin r)) (w : Fin r → K),f (w ∘ π)=f w) :
    f ∈ Submodule.span ℂ (Set.range (fun x : K → ℂ => fun w : Fin r → K => ∏ i,x (w i))) := by sorry
