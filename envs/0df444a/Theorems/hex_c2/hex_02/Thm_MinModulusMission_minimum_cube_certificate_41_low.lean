-- Prove2me | Theorems.hex_c2.hex_02.Thm_MinModulusMission_minimum_cube_certificate_41_low
-- name    : MinModulusMission.minimum_cube_certificate_41_low
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T11:09:58.143049+00:00
-- url     : https://prove2.me/theorems/c202cfaf-8407-45d1-b1d9-1bd90857a131
-- title:
--   Normalized five-cube obstruction certificate modulo 41, second representative from 0 to 7
-- statement:
--   For modulus $q=41$ and every integer $b$ with $0\le b<8$, the normalized five-cube obstruction certificate succeeds. Thus there is no increasing tuple $1<b<c<d<e<q$ passing all its necessary tests: proper subset-sum masks and fewer than two doubled targets for each prefix; no doubled atom in a prefix cube except zero or a prefix atom; three odd representatives at modulus 40; and no relation $2a+3a'=1+b+c+d+e$ modulo $q$ using tuple entries. This is one range of the exhaustive finite check. The soundness of those tests for minimum rigidity is established separately in the assembled quotient theorem.
-- source:
--   A partition of the previously kernel-checked complete certificate. Split to meet the Prove2Me compile limit.

import Definitions.hex_1d.hex_e0.Def_MinModulusFiniteCubeCertificate

theorem MinModulusMission.minimum_cube_certificate_41_low (b : ℕ) (hlo : 0 ≤ b) (hhi : b < 8) : MinimumCubeFinite.cert 41 b = true := by sorry
