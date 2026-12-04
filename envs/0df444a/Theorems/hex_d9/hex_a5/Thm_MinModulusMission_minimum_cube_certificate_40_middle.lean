-- Prove2me | Theorems.hex_d9.hex_a5.Thm_MinModulusMission_minimum_cube_certificate_40_middle
-- name    : MinModulusMission.minimum_cube_certificate_40_middle
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T11:09:57.304135+00:00
-- url     : https://prove2.me/theorems/d9a5304d-7ed5-47b8-a03e-731caabf5689
-- title:
--   Normalized five-cube obstruction certificate modulo 40, second representative from 8 to 15
-- statement:
--   For modulus $q=40$ and every integer $b$ with $8\le b<16$, the normalized five-cube obstruction certificate succeeds. Thus there is no increasing tuple $1<b<c<d<e<q$ passing all its necessary tests: proper subset-sum masks and fewer than two doubled targets for each prefix; no doubled atom in a prefix cube except zero or a prefix atom; three odd representatives at modulus 40; and no relation $2a+3a'=1+b+c+d+e$ modulo $q$ using tuple entries. This is one range of the exhaustive finite check. The soundness of those tests for minimum rigidity is established separately in the assembled quotient theorem.
-- source:
--   A partition of the previously kernel-checked complete certificate. Split to meet the Prove2Me compile limit.

import Definitions.hex_1d.hex_e0.Def_MinModulusFiniteCubeCertificate

theorem MinModulusMission.minimum_cube_certificate_40_middle (b : ℕ) (hlo : 8 ≤ b) (hhi : b < 16) : MinimumCubeFinite.cert 40 b = true := by sorry
