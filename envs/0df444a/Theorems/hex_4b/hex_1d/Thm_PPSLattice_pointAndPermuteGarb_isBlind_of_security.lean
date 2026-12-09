-- Prove2me | Theorems.hex_4b.hex_1d.Thm_PPSLattice_pointAndPermuteGarb_isBlind_of_security
-- name    : PPSLattice.pointAndPermuteGarb_isBlind_of_security
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:01:27.717644+00:00
-- url     : https://prove2.me/theorems/4b1d8166-be42-54e5-b441-cec3e78d953f
-- title:
--   Perfect correctness and exact blindness of the concrete garbler
-- statement:
--   For the concrete garbler, the remaining blindness-interface assumption is computational security in the mission’s public-parameter game. Supportwise length, perfect correctness on the mission evaluator, and exact uniform simulation for a uniform output already hold for arbitrary gate-mask functions.
-- source:
--   WW24, Definition 4.1 and Theorem 4.2, point-and-permute construction, https://opencryptology.org/2024/1486/versions/20260428T172000Z.pdf#page=12. Mission theorem https://prove2.me/theorems/2bc496c7-4311-5ed6-8c51-03f4475517d8.

import Definitions.hex_42.hex_0d.Def_PPSLattice_PointAndPermuteGarb
open PPSLattice
set_option autoImplicit false

theorem PPSLattice.pointAndPermuteGarb_isBlind_of_security (F : GarbRows.PRFFamily)
    (security : ∀ A : RestrictedDec.Adversary, A.Valid →
      NoisyOWMPC.Negligible fun lam =>
        |(((GarbRows.publicScheme F).game A lam) true).toReal - 1 / 2|) :
    (GarbRows.publicScheme F).IsBlind := by sorry
