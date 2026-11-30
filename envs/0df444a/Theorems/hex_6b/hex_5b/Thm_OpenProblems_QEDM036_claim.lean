-- Prove2me | Theorems.hex_6b.hex_5b.Thm_OpenProblems_QEDM036_claim
-- name    : OpenProblems.QEDM036.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:04:19.281615+00:00
-- url     : https://prove2.me/theorems/6b5b144c-ef5d-50f9-b3f2-eb54ed63b5c6
-- title:
--   Finding Huang's vertex
-- statement:
--   HUANG (black-box form): the input is the table of f : [2^{n-1}+1] → {0,1}^n, read bit by bit. Output either i ≠ j in [2^{n-1}+1] with f(i) = f(j), or i, j_1, …, j_m in [2^{n-1}+1] with m = ⌈√n⌉ such that f(j_1),…,f(j_m) are distinct and each is at Hamming distance 1 from f(i). Claim: HUANG ∈ PPP^dt, i.e. there is a constant c such that for every n, HUANG_n reduces to PIGEON_m with m ≤ (n+2)^c by a decision-tree reduction of depth ≤ (n+2)^c. Every PIGEON input bit is a depth-bounded decision tree on the HUANG input, and every PIGEON solution maps back to a HUANG solution by such a tree. (The white-box circuit version follows from a uniform such reduction. The white-box negative answer would imply FP ≠ PPP. Which class contains HUANG if Claim fails is a follow-up and not part of Claim.)
-- source:
--   QED open problem QED-M036, https://floration.github.io/QED/#QED-M036

import Mathlib
import Definitions.hex_82.hex_11.Def_QED_M036

namespace OpenProblems.QEDM036
theorem claim : Claim := by sorry
end OpenProblems.QEDM036
