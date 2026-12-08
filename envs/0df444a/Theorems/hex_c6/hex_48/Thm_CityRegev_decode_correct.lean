-- Prove2me | Theorems.hex_c6.hex_48.Thm_CityRegev_decode_correct
-- name    : CityRegev.decode_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:12.395359+00:00
-- url     : https://prove2.me/theorems/c64836e0-6acf-5e31-8939-7c65bd8342a1
-- title:
--   Decoding $e+\mu\lfloor q/2\rfloor$ with a small error $e$
-- statement:
--   Let $q\ge1$, $e\in\mathbb{Z}_q$ and $\mu\in\{0,1\}$. Write $|v|$ for the absolute value of the representative of $v\in\mathbb{Z}_q$ in $(-q/2,q/2]$. If $2|e|<\lfloor q/2\rfloor$ then $\mathrm{decode}(e+\mu\lfloor q/2\rfloor)=\mu$, where $\mathrm{decode}(v)=1$ iff $|v-\lfloor q/2\rfloor|<|v|$.
-- source:
--   cf. O. Regev, On lattices, learning with errors, random linear codes, and cryptography, STOC 2005 / J. ACM 2009, https://arxiv.org/abs/2401.03703 (correctness argument of the cryptosystem) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_39.hex_38.Def_CityRegev

namespace CityRegev

open Matrix

/-- Decoding with bounded error (cf. the correctness argument of Regev 2005):
if `2·|e| < ⌊q/2⌋` then `e + μ⌊q/2⌋` decodes to `μ`. -/
theorem decode_correct {q : ℕ} [NeZero q] (e : ZMod q) (μ : Bool)
    (he : 2 * absZ e < q / 2) : decode (e + encBit q μ) = μ := by sorry

end CityRegev
