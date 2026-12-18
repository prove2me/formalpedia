-- Prove2me | Theorems.hex_56.hex_d4.Thm_KidneyCore_remark_3
-- name    : KidneyCore.remark_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:14.851283+00:00
-- url     : https://prove2.me/theorems/56d4311f-526b-5b6f-bc67-d759d1c01f58
-- title:
--   Remark 3 — per-organization donor cap
-- statement:
--   In a (well-formed) pairwise economy, if $\nu$ is the maximum independent odd-cycle number, some $\nu$-supplemented-core exchange can charge no more than $\lceil |U_i|/3\rceil$ added donors to any organization $i$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.10725v2, Remark 3

import Definitions.hex_88.hex_6c.Def_KidneyCore_IsIndependentOddCycleNumber
import Definitions.hex_dc.hex_04.Def_KidneyCore_ParetoOptimal

namespace KidneyCore

/-- Remark 3, arXiv:2602.10725v2, p. 14: a `ν(G)`-supplemented-core exchange whose donors can be charged so organization `i`
uses at most `⌈|Uᵢ|/3⌉`. -/
theorem remark_3 {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) (hE : E.WellFormed) (ν : ℕ)
    (hpairwise : E.graph.cycleBound = 2)
    (hν : IsIndependentOddCycleNumber E.graph ν) :
    HasChargedSupplementedCore E ν
      (fun i => ceilThird (organizationPatientCount E i)) := by sorry

end KidneyCore
