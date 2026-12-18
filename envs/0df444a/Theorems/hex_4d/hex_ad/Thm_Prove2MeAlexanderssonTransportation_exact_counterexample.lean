-- Prove2me | Theorems.hex_4d.hex_ad.Thm_Prove2MeAlexanderssonTransportation_exact_counterexample
-- name    : Prove2MeAlexanderssonTransportation.exact_counterexample
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:26:14.723669+00:00
-- url     : https://prove2.me/theorems/4dadb692-2d76-59d8-98d4-fe0ec45b3f44
-- title:
--   The size-twelve margin instance has exactly two nonreal roots
-- statement:
--   The transportation polytope with row margins (1,1,12) and thirteen column margins (2,1,…,1) has exactly two nonreal Ehrhart numerator roots counted with multiplicity. [Original source](https://github.com/PerAlexandersson/RealRooted/issues/2627) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-transportation/proof.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-transportation/sources.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-transportation/FORMALIZATION.md)
-- source:
--   Per Alexandersson, transportation polytopes with an entry above one in both margin vectors, https://github.com/PerAlexandersson/RealRooted/issues/2627

import Definitions.hex_5c.hex_0f.Def_Prove2MeAlexanderssonTransportation

open Prove2MeAlexanderssonTransportation

open scoped BigOperators

theorem Prove2MeAlexanderssonTransportation.exact_counterexample :
    nonrealMultiplicity (hStar 12)=2 := by sorry
