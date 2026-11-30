-- Prove2me | Theorems.hex_8e.hex_1b.Thm_Helfgott_mobiusHarmonicPair064_checked
-- name    : Helfgott.mobiusHarmonicPair064_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-09T01:51:43.961349+00:00
-- url     : https://prove2.me/theorems/8e1bf511-cba3-49d1-967c-c06af64de222
-- title:
--   Mertens harmonic certificate on [1048576, 1064960)
-- statement:
--   For the fixed candidate Möbius and Mertens-prefix tables, every prefix-sum recurrence and rounded harmonic-upper-bound check succeeds for integers $n$ with $1048576\le n<1064960$. At scale $Q=10^9$, the total checked bound for this interval is $U=5393034776$. The complete interval certificates combine with the proved soundness theorem to bound the initial Möbius integral.
-- source:
--   Original finite arithmetic certificate toward O. Ramare, From explicit estimates for primes to explicit estimates for the Mobius function, Acta Arithmetica 157 (2013), section 9, Lemma 9.1. https://www.impan.pl/shop/en/publication/transaction/download/product/82991. Fixed integer tables and kernel-checked interval computations for the Helfgott minor-arc Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_37.hex_f5.Def_Helfgott_MobiusHarmonicTable1078853
open Helfgott

namespace Helfgott

theorem mobiusHarmonicPair064_checked : mobiusHarmonicTreeCheck (mobiusTreeValue 16 mobiusTable1200001) (mobiusPrefixValue 16 mobiusHarmonic1078853) 1000000000 1078853 9 1048576 (MobiusHarmonicTree.branch 5393034776 mobiusHarmonicBlock128 mobiusHarmonicBlock129) = true := by sorry

end Helfgott
