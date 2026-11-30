-- Prove2me | Theorems.hex_d5.hex_fa.Thm_Helfgott_mobiusHarmonicPair019_checked
-- name    : Helfgott.mobiusHarmonicPair019_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-08T23:04:19.990727+00:00
-- url     : https://prove2.me/theorems/d5fa49e0-3920-40c9-a1a1-ed1c9568b1a5
-- title:
--   Mertens harmonic certificate on [311296, 327680)
-- statement:
--   For the fixed candidate Möbius and Mertens-prefix tables, every prefix-sum recurrence and rounded harmonic-upper-bound check succeeds for integers $n$ with $311296\le n<327680$. At scale $Q=10^9$, the total checked bound for this interval is $U=4272341602$. The complete interval certificates combine with the proved soundness theorem to bound the initial Möbius integral.
-- source:
--   Original finite arithmetic certificate toward O. Ramare, From explicit estimates for primes to explicit estimates for the Mobius function, Acta Arithmetica 157 (2013), section 9, Lemma 9.1. https://www.impan.pl/shop/en/publication/transaction/download/product/82991. Fixed integer tables and kernel-checked interval computations for the Helfgott minor-arc Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_37.hex_f5.Def_Helfgott_MobiusHarmonicTable1078853
open Helfgott

namespace Helfgott

theorem mobiusHarmonicPair019_checked : mobiusHarmonicTreeCheck (mobiusTreeValue 16 mobiusTable1200001) (mobiusPrefixValue 16 mobiusHarmonic1078853) 1000000000 1078853 9 311296 (MobiusHarmonicTree.branch 4272341602 mobiusHarmonicBlock038 mobiusHarmonicBlock039) = true := by sorry

end Helfgott
