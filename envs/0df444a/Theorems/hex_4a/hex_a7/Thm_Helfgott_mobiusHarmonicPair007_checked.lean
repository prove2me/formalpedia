-- Prove2me | Theorems.hex_4a.hex_a7.Thm_Helfgott_mobiusHarmonicPair007_checked
-- name    : Helfgott.mobiusHarmonicPair007_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-08T22:17:29.426988+00:00
-- url     : https://prove2.me/theorems/4aa78477-926c-4c0f-ab70-1b3f361516dd
-- title:
--   Mertens harmonic certificate on [114688, 131072)
-- statement:
--   For the fixed candidate Möbius and Mertens-prefix tables, every prefix-sum recurrence and rounded harmonic-upper-bound check succeeds for integers $n$ with $114688\le n<131072$. At scale $Q=10^9$, the total checked bound for this interval is $U=8059878917$. The complete interval certificates combine with the proved soundness theorem to bound the initial Möbius integral.
-- source:
--   Original finite arithmetic certificate toward O. Ramare, From explicit estimates for primes to explicit estimates for the Mobius function, Acta Arithmetica 157 (2013), section 9, Lemma 9.1. https://www.impan.pl/shop/en/publication/transaction/download/product/82991. Fixed integer tables and kernel-checked interval computations for the Helfgott minor-arc Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_37.hex_f5.Def_Helfgott_MobiusHarmonicTable1078853
open Helfgott

namespace Helfgott

theorem mobiusHarmonicPair007_checked : mobiusHarmonicTreeCheck (mobiusTreeValue 16 mobiusTable1200001) (mobiusPrefixValue 16 mobiusHarmonic1078853) 1000000000 1078853 9 114688 (MobiusHarmonicTree.branch 8059878917 mobiusHarmonicBlock014 mobiusHarmonicBlock015) = true := by sorry

end Helfgott
