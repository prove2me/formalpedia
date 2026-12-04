-- Prove2me | Theorems.hex_d8.hex_1b.Thm_PNPMission_zwick_analytic_bound
-- name    : PNPMission.zwick_analytic_bound
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T13:31:11.475854+00:00
-- url     : https://prove2.me/theorems/d81b9cca-5efc-590b-95dd-492bc17fdd9b
-- title:
--   Local rounding inequality for MAX NAE-3SAT with ratio 0.9086
-- statement:
--   For all real $a,b,d\in[-1,1]$ that are the pairwise correlations of a local distribution on the eight assignments of a clause (`Local a b d`), the expected value of the rounding with parameter $c=979/1000$ (`roundedScore`, built from $\arccos$ of the correlations) is at least $\frac{4543}{5000}$ times the relaxed value `score a b d` of the clause. The proof is in the Lean kernel, from rational enclosures of the trigonometric functions.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/ZwickAnalyticBound.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Definitions.hex_14.hex_9d.Def_PNPMission_SDP_ZwickAnalyticBound
open Real PNPMission.Zwick

theorem PNPMission.zwick_analytic_bound : AnalyticBound (979/1000) (4543/5000) := by sorry
