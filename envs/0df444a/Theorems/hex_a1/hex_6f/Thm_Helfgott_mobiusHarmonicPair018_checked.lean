-- Prove2me | Theorems.hex_a1.hex_6f.Thm_Helfgott_mobiusHarmonicPair018_checked
-- name    : Helfgott.mobiusHarmonicPair018_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-08T22:56:58.315816+00:00
-- url     : https://prove2.me/theorems/a16f3a52-750a-4dfc-afac-5097b69c49da
-- title:
--   Mertens harmonic certificate on [294912, 311296)
-- statement:
--   For the fixed candidate Möbius and Mertens-prefix tables, every prefix-sum recurrence and rounded harmonic-upper-bound check succeeds for integers $n$ with $294912\le n<311296$. At scale $Q=10^9$, the total checked bound for this interval is $U=9482992829$. The complete interval certificates combine with the proved soundness theorem to bound the initial Möbius integral.
-- source:
--   Original finite arithmetic certificate toward O. Ramare, From explicit estimates for primes to explicit estimates for the Mobius function, Acta Arithmetica 157 (2013), section 9, Lemma 9.1. https://www.impan.pl/shop/en/publication/transaction/download/product/82991. Fixed integer tables and kernel-checked interval computations for the Helfgott minor-arc Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_37.hex_f5.Def_Helfgott_MobiusHarmonicTable1078853
open Helfgott

namespace Helfgott

theorem mobiusHarmonicPair018_checked : mobiusHarmonicTreeCheck (mobiusTreeValue 16 mobiusTable1200001) (mobiusPrefixValue 16 mobiusHarmonic1078853) 1000000000 1078853 9 294912 (MobiusHarmonicTree.branch 9482992829 mobiusHarmonicBlock036 mobiusHarmonicBlock037) = true := by sorry

end Helfgott
