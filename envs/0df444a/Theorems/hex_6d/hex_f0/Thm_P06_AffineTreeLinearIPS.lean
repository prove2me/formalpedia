-- Prove2me | Theorems.hex_6d.hex_f0.Thm_P06_AffineTreeLinearIPS
-- name    : P06_AffineTreeLinearIPS
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T22:29:43.670952+00:00
-- url     : https://prove2.me/theorems/6df084fc-7843-5260-85bb-f5f857d30837
-- title:
--   Adaptive affine gluing preserves homogeneous source-linearity at one degree per test
-- statement:
--   For finite raw and original generator index types, let an adaptive binary tree query affine Boolean tests over F₂. At every leaf require an ordinary IPS certificate for the original generators and native Boolean axioms augmented only by the path equations. Suppose each certificate is homogeneous linear in all source slots, including each path slot, with arbitrary separate raw polynomial coefficients. If the total degree in all inputs plus the depth is at most B at every leaf, there exists a root certificate of the same homogeneous source-linear form using only the original and Boolean slots, of total degree at most B. Repeated and constant tests and a root leaf are allowed.
-- source:
--   Source-linear strengthening of the adaptive affine gluing argument in candidate P06:v3:20261218T024545Z:01 (record 2a56be8c). Uses the public P06_AffineTreeModel definition. The earlier P06_AffineTreeIPS theorem gives an unrestricted certificate and is not used to infer source-linearity.

import Definitions.hex_1b.hex_a5.Def_P06_AffineTreeLinearModel

theorem P06_AffineTreeLinearIPS : AffineIPS.Linear.Statement := by sorry
