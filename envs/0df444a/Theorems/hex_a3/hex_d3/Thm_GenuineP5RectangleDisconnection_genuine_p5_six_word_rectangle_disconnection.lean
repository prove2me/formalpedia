-- Prove2me | Theorems.hex_a3.hex_d3.Thm_GenuineP5RectangleDisconnection_genuine_p5_six_word_rectangle_disconnection
-- name    : GenuineP5RectangleDisconnection.genuine_p5_six_word_rectangle_disconnection
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:36:04.189564+00:00
-- url     : https://prove2.me/theorems/a3d38ed3-dc0a-5cf4-8cf3-e5af81df9679
-- title:
--   Frozen genuine P₅ fiber is disconnected by four-word rectangle moves
-- statement:
--   Starting with triangle edges 12, 13, 23, insert vertices 4 and 5 by choosing an existing undirected edge at each stage. Give a law nonnegative real weights on genuine complete two-step words, zero weight on non-genuine words, total mass one, and stage-4 and stage-5 edge marginals 1/3 on each of 12, 13, 23 and 0 on 14, 24, 34. The full fiber equals exactly lambda(t)=(t,1/3-t,1/3-t,t,t,1/3-t,0,...,0), in word order (12,13),(12,23),(13,12),(13,23),(23,12),(23,13), for 0≤t≤1/3. Thus it is non-singleton. A legal four-word rectangle move chooses four distinct genuine words whose stage-edge incidence vectors satisfy chi_a+chi_d=chi_b+chi_c and changes their coefficients by a scalar multiple of that signed relation, with both before and after laws in the fiber (hence nonnegative and preserving all target marginals). The two alternating endpoint laws lambda(1/3) and lambda(0) are not joined by any finite sequence of such moves.
-- source:
--   V3-C02, frozen claim pn2-genuine-p5-six-cycle-rectangle-disconnection-v3 (MIG:V3-C02), source commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7

import Definitions.hex_33.hex_08.Def_T69LegacyP5Fiber

theorem GenuineP5RectangleDisconnection.genuine_p5_six_word_rectangle_disconnection : GenuineP5RectangleDisconnection.Fiber = GenuineP5RectangleDisconnection.ParameterizedFiber ∧ (∃ p q : GenuineP5RectangleDisconnection.Law, p ∈ GenuineP5RectangleDisconnection.Fiber ∧ q ∈ GenuineP5RectangleDisconnection.Fiber ∧ p ≠ q) ∧ ¬ Relation.ReflTransGen GenuineP5RectangleDisconnection.RectangleMove GenuineP5RectangleDisconnection.endpointPlus GenuineP5RectangleDisconnection.endpointMinus := by sorry
