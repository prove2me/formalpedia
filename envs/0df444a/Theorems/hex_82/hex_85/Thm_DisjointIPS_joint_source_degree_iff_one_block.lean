-- Prove2me | Theorems.hex_82.hex_85.Thm_DisjointIPS_joint_source_degree_iff_one_block
-- name    : DisjointIPS.joint_source_degree_iff_one_block
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:23:43.756143+00:00
-- url     : https://prove2.me/theorems/82857507-7748-5e08-bff2-5d3641e5a933
-- title:
--   Exact bounded-source-degree disjunction for IPS on disjoint polynomial blocks
-- statement:
--   Over an arbitrary field, for every degree cutoff d the disjoint union of two polynomial constraint systems has an IPS certificate of semantic total degree at most d before substitution if and only if one block does. Consequently the least source degree of the union is the minimum of the two least degrees, with infinity when there is no certificate. Placeholders may repeat and no circuit-size or originality claim is made.
-- source:
--   Formalized research result, inventory entry P06-14.

import Definitions.hex_a9.hex_39.Def_B66P0614
open DisjointIPS
open scoped TensorProduct

theorem DisjointIPS.joint_source_degree_iff_one_block {F X I Y J : Type} [Field F] (A : I → MvPolynomial X F) (B : J → MvPolynomial Y F) (d : Nat) : DisjointIPS.jointCert A B d ↔ DisjointIPS.localCert A d ∨ DisjointIPS.localCert B d := by sorry
