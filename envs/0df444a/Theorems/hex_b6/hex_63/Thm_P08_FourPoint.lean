-- Prove2me | Theorems.hex_b6.hex_63.Thm_P08_FourPoint
-- name    : P08_FourPoint
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:44:13.734561+00:00
-- url     : https://prove2.me/theorems/b663105c-ec52-5fd1-bee6-74978107f273
-- title:
--   Single deletions and the ordinary-arc threshold for the four points 0, r, 3r, 4r
-- statement:
--   For every integer r ≥ 1, no integer center c with 0 ≤ c < 4r+1 is near all four positions 0, r, 3r, 4r. Removing r leaves the occupied center 4r covering the other three; removing 3r leaves the occupied center 0 covering the other three. Removing 0 or 4r leaves no covering center in that range. On the original four positions the ordinary arc 4r → r is legal for every such r. For r = 1 or 2, the arc r → 3r is legal; for r ≥ 3, none of the other occupied positions 0, r, 4r is a legal source for an arc to 3r.
-- source:
--   Historical P13 workbench B/P08-four-point-tightness-194800/Proof.lean (SHA-256 a11c1b13c4d73c8bc949cfa71fe3c6dcb8b9450e88d798c494757928242a3396) and B/P08-four-point-ordinary-arcs-195800/Proof.lean (SHA-256 9d69e1b70050ad9567a209ba74c2e1203a6abf96a91bd5d14ec0482dd9daec24). Combined using their identical near predicate.

import Definitions.hex_ac.hex_fe.Def_P08_FourPointModel

theorem P08_FourPoint : FourPointRing.Statement := by sorry
