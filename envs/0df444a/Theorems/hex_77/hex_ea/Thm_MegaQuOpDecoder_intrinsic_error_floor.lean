-- Prove2me | Theorems.hex_77.hex_ea.Thm_MegaQuOpDecoder_intrinsic_error_floor
-- name    : MegaQuOpDecoder.intrinsic_error_floor
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:08.017143+00:00
-- url     : https://prove2.me/theorems/77ea697a-8c92-5eb3-a125-ee4c8eb5ab6f
-- title:
--   Intrinsic error floor — same-syndrome mechanisms with different CM flips defeat every decoder
-- statement:
--   Let $(H,p)$ be a detector error model with priors in $[0,1]$ and let $L\in\mathbb F_2^E$ be the readout-flip row ($L_e=1$ iff mechanism $e$ flips the CM outcome). Suppose two mechanisms $j\ne k$ produce exactly the same syndrome ($H_{dj}=H_{dk}$ for every detector $d$) but differ in whether they flip the CM outcome ($L_j\ne L_k$). A decoder is any function $f$ from syndromes to a readout correction in $\mathbb F_2$. Then:
--
--   (i) **No decoder distinguishes them.** For every decoder $f$ and every configuration $x$, $f$ mispredicts the readout flip on $x$ or on $x'=x+e_j+e_k$: $f(Hx)\ne L\cdot x$ or $f(Hx')\ne L\cdot x'$ (the two configurations have the same syndrome and opposite readout flips).
--
--   (ii) **Error floor.** If $0<p_j<1$ and $0<p_k<1$, there is a constant $c>0$, independent of the decoder, such that every decoder $f$ has readout-error probability $\Pr_p\big(f(Hx)\ne L\cdot x\big)\ge c$.
--
--   Differences from the source:
--   - reading: "there exist pairs of error mechanisms that produce exactly the same syndrome but differ in whether they flip the CM outcome" (a fact about the WCA circuits of [35], not derived in the paper) → hypothesis: mechanisms $j\ne k$ with identical columns and $L_j\ne L_k$; reason: the circuits are not in the paper, so the existence of such a pair is the theorem's premise.
--   - reading: "impose an intrinsic error floor on the corrected cat-state readout" → under $0<p_j<1$ and $0<p_k<1$ there is $c>0$, the same for every decoder, with readout-error probability $\ge c$; reason: an error floor is a positive lower bound uniform over decoders; the mechanisms must occur ($p>0$) and not occur with certainty ($p<1$), otherwise the pair is never ambiguous and the floor can be $0$ (e.g. $p_j=0$ removes mechanism $j$).
--   - encoding: decoder "from the syndrome data alone", CM outcome flip → any function from $\mathbb F_2^D$ to $\mathbb F_2$; a row $L$ with readout flip $L\cdot x$; probabilities as finite sums of independent Bernoulli weights; reason: Lean convention, no instance changes (the syndrome space is finite, so every decoder is measurable).
-- source:
--   Ye, Maksymov, Delfosse, arXiv:2608.25027v2, Intrinsic error floor of cat-state readout (Sec. II B, PDF 3), p. 3

import Mathlib
import Definitions.hex_3a.hex_6c.Def_MegaQuOpDecoder_DEM

set_option autoImplicit false

open Finset

namespace MegaQuOpDecoder

/-- Sec. II B, p. 3 — the intrinsic error floor of the cat-state readout.

Let `M` be a DEM with priors in `[0, 1]` and `L : E → ZMod 2` the readout-flip row (`L e = 1`
iff mechanism `e` flips the CM outcome). Suppose two mechanisms `j ≠ k` produce exactly the same
syndrome (identical detector columns) but differ in whether they flip the CM outcome
(`L j ≠ L k`). Then

(i) no decoder can distinguish them: for every decoder `dec` and every configuration `x`, `dec`
mispredicts the readout on `x` or on `x + e_j + e_k` (the two have the same syndrome and
opposite readout flips);

(ii) if both mechanisms occur with probability strictly between `0` and `1`, there is a
constant `c > 0`, independent of the decoder, bounding every decoder's readout-error
probability from below. -/
theorem intrinsic_error_floor {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E]
    [DecidableEq E] (M : DEM D E) (hM : M.IsValid) (L : E → ZMod 2) (j k : E) (hjk : j ≠ k)
    (hcol : ∀ d, M.check d j = M.check d k) (hL : L j ≠ L k) :
    (∀ (dec : Decoder D) (x : E → ZMod 2),
        dec (M.check.mulVec x) ≠ dotProduct L x ∨
          dec (M.check.mulVec (x + Pi.single j 1 + Pi.single k 1)) ≠
            dotProduct L (x + Pi.single j 1 + Pi.single k 1)) ∧
    (0 < M.prior j → M.prior j < 1 → 0 < M.prior k → M.prior k < 1 →
        ∃ c : ℝ, 0 < c ∧ ∀ dec : Decoder D, c ≤ readoutErrorProb M L dec) := by sorry

end MegaQuOpDecoder
