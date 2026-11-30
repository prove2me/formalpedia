-- Prove2me | Theorems.hex_c1.hex_82.Thm_Helfgott_mobiusValuePair021_checked
-- name    : Helfgott.mobiusValuePair021_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-08T23:10:49.673505+00:00
-- url     : https://prove2.me/theorems/c182a88a-2b1e-44cb-92f0-24c75a0941f4
-- title:
--   Mobius factor certificate on [344064, 360448)
-- statement:
--   For the fixed candidate Möbius table through 1200000, every prime-flag, prime-factor and Möbius recurrence check succeeds for integers $n$ with $344064\le n<360448$. These are finite arithmetic checks; with the other interval certificates and the proved soundness theorem, they identify the complete candidate table with the Möbius function.
-- source:
--   Original finite arithmetic certificate toward O. Ramare, From explicit estimates for primes to explicit estimates for the Mobius function, Acta Arithmetica 157 (2013), section 9, Lemma 9.1. https://www.impan.pl/shop/en/publication/transaction/download/product/82991. Fixed integer tables and kernel-checked interval computations for the Helfgott minor-arc Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
open Helfgott

namespace Helfgott

theorem mobiusValuePair021_checked : mobiusTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1200001 9 344064 (MobiusCertTree.branch mobiusTableBlock042 mobiusTableBlock043) = true := by sorry

end Helfgott
