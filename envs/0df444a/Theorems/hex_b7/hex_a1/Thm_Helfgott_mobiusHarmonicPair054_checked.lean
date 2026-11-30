-- Prove2me | Theorems.hex_b7.hex_a1.Thm_Helfgott_mobiusHarmonicPair054_checked
-- name    : Helfgott.mobiusHarmonicPair054_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-09T01:13:41.903239+00:00
-- url     : https://prove2.me/theorems/b7a105bb-d160-4146-b4c3-dfe49c4ed37d
-- title:
--   Mertens harmonic certificate on [884736, 901120)
-- statement:
--   For the fixed candidate Möbius and Mertens-prefix tables, every prefix-sum recurrence and rounded harmonic-upper-bound check succeeds for integers $n$ with $884736\le n<901120$. At scale $Q=10^9$, the total checked bound for this interval is $U=3476922321$. The complete interval certificates combine with the proved soundness theorem to bound the initial Möbius integral.
-- source:
--   Original finite arithmetic certificate toward O. Ramare, From explicit estimates for primes to explicit estimates for the Mobius function, Acta Arithmetica 157 (2013), section 9, Lemma 9.1. https://www.impan.pl/shop/en/publication/transaction/download/product/82991. Fixed integer tables and kernel-checked interval computations for the Helfgott minor-arc Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_37.hex_f5.Def_Helfgott_MobiusHarmonicTable1078853
open Helfgott

namespace Helfgott

theorem mobiusHarmonicPair054_checked : mobiusHarmonicTreeCheck (mobiusTreeValue 16 mobiusTable1200001) (mobiusPrefixValue 16 mobiusHarmonic1078853) 1000000000 1078853 9 884736 (MobiusHarmonicTree.branch 3476922321 mobiusHarmonicBlock108 mobiusHarmonicBlock109) = true := by sorry

end Helfgott
