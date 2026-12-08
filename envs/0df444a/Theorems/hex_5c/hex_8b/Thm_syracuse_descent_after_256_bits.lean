-- Prove2me | Theorems.hex_5c.hex_8b.Thm_syracuse_descent_after_256_bits
-- name    : syracuse_descent_after_256_bits
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T18:46:57.85487+00:00
-- url     : https://prove2.me/theorems/5c8be9f0-d42a-557d-9072-69a26dc61890
-- title:
--   Syracuse descent beyond the 256-bit certificate in 102 progressions
-- statement:
--   Let $T$ be the Syracuse map that sends a positive odd integer to the odd part of $3n+1$. The table records 102 triples $(K,r,t)$. For every row, each natural number in the progression $n\equiv r\pmod{2^K}$ belongs to the $27\bmod 32$ branch, its residue fails the mission's existing 256-bit affine certificate, and $T^t(n)<n$.
--
--   The exponents $K$ range from 257 to 360, and the witnesses $t$ range from 162 to 227. Each row certifies an entire progression with no upper bound on $n$.
-- source:
--   Explicit residue calculation for the Collatz mission’s 27 modulo 32 residual after the 256-bit certificate, https://prove2.me/theorems/5dc47a6d-281f-5c33-a102-af969b1d1c53. For the coefficient stopping-time method see Riho Terras, A stopping time problem on the positive integers, Acta Arith. 30 (1976), 241–252, Section 2, https://doi.org/10.4064/aa-30-3-241-252.

import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
set_option maxRecDepth 16384

theorem syracuse_descent_after_256_bits (n bits residue steps : ℕ)
    (row : (bits, residue, steps) ∈ ([
  (257, 191648795, 162), (257, 198785275, 162), (257, 234276859, 162),
  (257, 915057051, 162), (257, 953132827, 162), (257, 1262837275, 162),
  (257, 1825729787, 162), (257, 1842460443, 162), (257, 2081097499, 162),
  (259, 838316283, 163), (259, 1342883611, 163), (259, 1863221851, 163),
  (260, 246666523, 164), (260, 527881499, 164), (260, 805914395, 164),
  (260, 847229179, 164), (260, 901618971, 164), (260, 1074864155, 164),
  (260, 1849864443, 164), (262, 573489307, 165), (262, 573518619, 165),
  (262, 913720347, 165), (262, 1081913947, 165), (262, 1890844443, 165),
  (264, 251159387, 166), (264, 520002331, 166), (264, 753092603, 166),
  (265, 140394587, 167), (265, 219259131, 167), (265, 479876379, 167),
  (265, 490362651, 167), (265, 1627612955, 167), (265, 1925157115, 167),
  (267, 881327899, 168), (268, 412110619, 169), (268, 636771867, 169),
  (268, 1028372571, 169), (268, 1065929883, 169), (268, 1311435803, 169),
  (268, 1438845723, 169), (268, 1806501147, 169), (270, 391579419, 170),
  (270, 1225293083, 170), (272, 241415963, 171), (272, 261678363, 171),
  (272, 1324815003, 171), (272, 1437996827, 171), (272, 1481369691, 171),
  (273, 193618011, 172), (273, 2011267355, 172), (275, 287206651, 173),
  (276, 670837851, 174), (276, 852146267, 174), (276, 1816609371, 174),
  (276, 1858574427, 174), (278, 1088854811, 175), (278, 1649395483, 175),
  (279, 550208667, 176), (279, 1637817115, 176), (279, 1638570779, 176),
  (279, 1773083419, 176), (279, 1795760155, 176), (281, 183238907, 177),
  (281, 551313435, 177), (281, 581934107, 177), (281, 1009951131, 177),
  (281, 1534127387, 177), (281, 1657929499, 177), (283, 1455837435, 178),
  (286, 20132507, 180), (286, 1080727643, 180), (286, 1818225051, 180),
  (287, 647336603, 181), (289, 401306907, 182), (289, 1799475035, 182),
  (291, 1809368347, 183), (291, 1996118811, 183), (292, 640431195, 184),
  (292, 1136874779, 184), (294, 272473947, 185), (294, 1218245915, 185),
  (294, 1608327419, 185), (295, 1009639195, 186), (297, 841058075, 187),
  (297, 1012039419, 187), (297, 1707352859, 187), (300, 1734541595, 189),
  (303, 1657249627, 191), (306, 1473110779, 193), (308, 56924955, 194),
  (314, 383606875, 198), (319, 1809212059, 201), (324, 293824283, 204),
  (325, 1309431803, 205), (329, 348236187, 207), (333, 367853339, 210),
  (335, 1467707995, 211), (338, 217987163, 213), (346, 1802411547, 218),
  (348, 661398811, 219), (356, 1232261787, 224), (360, 2115185915, 227)
] : List (ℕ × ℕ × ℕ)))
    (hmod : n % 2 ^ bits = residue) :
    n % 32 = 27 ∧ syracuseAffineCertificate 256 (n % 2 ^ 256) = false ∧
      syracuseStep^[steps] n < n := by sorry
