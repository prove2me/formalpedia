-- Prove2me | Theorems.hex_90.hex_d6.Thm_PNPMission_sdp_level_search_complete
-- name    : PNPMission.sdp_level_search_complete
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T13:31:05.296148+00:00
-- url     : https://prove2.me/theorems/90d60228-8f98-5d3f-85b1-1d30cc2269e0
-- title:
--   Rational level search for the basic SDP relaxation succeeds within a polynomial number of iterations
-- statement:
--   Let $\Psi$ be a MAX NAE-3SAT instance with $m>0$ clauses on distinct variables, and let $t\le(1+1/400000)m$ be a target level. If some rational parameter matrix $U$ passes the weak feasibility check of the relaxation and has relaxed value at least $t+\eta_m$ (with the margin $\eta_m$ = `levelEta m`), then the executable rational ellipsoid search `levelSearch`, started from the ball of radius `levelOuter m` and run for `levelFuel m` $=4(k+1)k(25+2m)+1$ iterations with $k=9m^2$, returns a matrix that passes the level test.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidGlobalLevel.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Definitions.hex_f9.hex_e0.Def_PNPMission_SDP_EllipsoidGlobalLevel
open Matrix MeasureTheory PNP.Gadget PNP.Semantics PNPMission.RationalPsd PNPMission.Ellipsoid PNPMission.BHPZLink PNPMission.BHPZLink.SdpRepair

theorem PNPMission.sdp_level_search_complete {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hm : 0 < m) (hd : ∀ i, Distinct (Ψ i)) (t : ℚ)
    (ht : t ≤ (1+1/400000:ℚ)*(m:ℚ))
    (U : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (hU : weakCheck Ψ (chart U) (chart_symmetric U) = true)
    (hval : t+levelEta m ≤ sdpVal ((chart U).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ) :
    ∃ V, levelSearch Ψ t (levelFuel m) (initialEllipsoid (3*m*(3*m)) (levelOuter m)) = some V := by sorry
