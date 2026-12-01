-- Prove2me | Theorems.hex_c1.hex_2f.Thm_BooleanPullbackOverlapCount_fullClaim
-- name    : BooleanPullbackOverlapCount.fullClaim
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T13:57:00.505492+00:00
-- url     : https://prove2.me/theorems/c12fb6a1-b35c-510f-9f32-b84c45dcfa39
-- title:
--   Bounded-overlap Boolean definition pullbacks for extended IPS
-- statement:
--   Open candidate. Let n ≥ 1, and let an ordered Boolean definition DAG have fan-in-at-most-two AND, OR, and NOT gates. Suppose every path contains at most k binary gates whose input supports overlap. The candidate states that each original variable occurs at most 2^k times in any unfolded wire, and that a shared S-gate extended IPS certificate of joint semantic degree D has a formal pullback of size O(S+g) and joint degree at most 2n·2^k·D, where g is the number of definition gates. The original constraints must include every original-variable Boolean axiom; a root assertion is preserved only when already among the original constraints. The extended system also contains every wire's Boolean axiom and the standard gate-local Tseitin clauses. The returned certificate equals formal substitution into the source certificate and retains both IPS identities. The big-O constant is uniform across all instances. This claim is not a general CNF upper bound, not a proof of P06, and not an originality claim.
-- source:
--   Research candidate P06:377 and P06:372-376; event P06:v2:20261130T005945Z:01, fixed source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Definitions.hex_d4.hex_16.Def_Def_BooleanPullbackOverlapCount

theorem BooleanPullbackOverlapCount.fullClaim : BooleanPullbackOverlapCount.FullClaim := by sorry
