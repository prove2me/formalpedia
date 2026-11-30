-- Prove2me | Theorems.hex_67.hex_1d.Thm_OpenProblems_QEDM144_claim
-- name    : OpenProblems.QEDM144.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:56:51.873542+00:00
-- url     : https://prove2.me/theorems/671d8a1b-36bf-4944-aa63-a450b937ddc4
-- title:
--   Joint residues of the largest prime factors of n and n+1
-- statement:
--   Let P(n) denote the largest prime factor of n >= 2. Prove that for every q >= 2 and a,b in (Z/qZ)^x, the natural density of {n >= 2: P(n) = a, P(n+1) = b (mod q)} equals phi(q)^{-2}. In particular (q=10), for all a,b in {1,3,7,9}, #{2<=n<=x: P(n)=a, P(n+1)=b (mod 10)} ~ x/16. (A logarithmic-density version is a natural first step.)
-- source:
--   QED open problem QED-M144, https://floration.github.io/QED/#QED-M144

import Mathlib
import Definitions.hex_d9.hex_8c.Def_QED_M144

namespace OpenProblems.QEDM144
theorem claim : Claim := by sorry
end OpenProblems.QEDM144
