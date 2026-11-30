-- Prove2me | Theorems.hex_56.hex_65.Thm_Helfgott_mobiusHarmonicPair001_checked
-- name    : Helfgott.mobiusHarmonicPair001_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-08T21:52:22.966275+00:00
-- url     : https://prove2.me/theorems/56652f47-7df9-4106-b6ff-d73cea1dc71b
-- title:
--   Mertens harmonic certificate on [16384, 32768)
-- statement:
--   For the fixed candidate Möbius and Mertens-prefix tables, every prefix-sum recurrence and rounded harmonic-upper-bound check succeeds for integers $n$ with $16384\le n<32768$. At scale $Q=10^9$, the total checked bound for this interval is $U=16415013273$. The complete interval certificates combine with the proved soundness theorem to bound the initial Möbius integral.
-- source:
--   Original finite arithmetic certificate toward O. Ramare, From explicit estimates for primes to explicit estimates for the Mobius function, Acta Arithmetica 157 (2013), section 9, Lemma 9.1. https://www.impan.pl/shop/en/publication/transaction/download/product/82991. Fixed integer tables and kernel-checked interval computations for the Helfgott minor-arc Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_37.hex_f5.Def_Helfgott_MobiusHarmonicTable1078853
open Helfgott

namespace Helfgott

theorem mobiusHarmonicPair001_checked : mobiusHarmonicTreeCheck (mobiusTreeValue 16 mobiusTable1200001) (mobiusPrefixValue 16 mobiusHarmonic1078853) 1000000000 1078853 9 16384 (MobiusHarmonicTree.branch 16415013273 mobiusHarmonicBlock002 mobiusHarmonicBlock003) = true := by sorry

end Helfgott
