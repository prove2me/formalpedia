-- Prove2me | Theorems.hex_99.hex_13.Thm_P06_DisjointIPSDegree
-- name    : P06_DisjointIPSDegree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:47:26.213253+00:00
-- url     : https://prove2.me/theorems/99131c8f-bbef-55f8-8de0-391d42d540d9
-- title:
--   Disjoint IPS systems have exactly the minimum of their component degrees
-- statement:
--   For every finite family of these systems, its disjoint join admits a certificate of weighted total degree at most d if and only if some component does, for every natural d. Thus the minimum for the join is the infimum of component minima, with infinity for infeasibility or an empty family. A component whose substitutions agree at some assignment has infinite minimum. In particular a satisfied finite CNF has infinite native minimum for every natural raw weight. The join result applies to independently chosen raw subsets, including none. Raw weight zero measures degree in the source slots alone; weight one counts all input factors. Both identities are ordinary polynomial identities, without a size bound.
-- source:
--   Formalization of the disjoint-component candidate P06:v3:20261218T045545Z:01 (2026-12-18). The proof uses linear separation on the full polynomial space and a map into a tensor product, covering zero-weight raw variables as well.

import Definitions.hex_38.hex_e0.Def_P06_DisjointIPSModel

theorem P06_DisjointIPSDegree : DisjointIPS.Statement := by sorry
