-- Prove2me | Theorems.hex_62.hex_52.Thm_FacilityIncompatibilities_UniformMatroid_LS_init_glue
-- name    : FacilityIncompatibilities.UniformMatroid.LS.init_glue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:52:46.024305+00:00
-- url     : https://prove2.me/theorems/625275f7-d9c9-5401-9d78-0f0cffc1e053
-- title:
--   The initial evaluation of $V_F$ succeeds
-- statement:
--   For a valid encoded instance $E$ whose full facility set $V_F$ is feasible, the evaluation of $V_F$ by the algorithm succeeds (`feasSig`) and its score is at most $b\sum_{j,i}D(j,i)+aF_0m$. This is the starting point of the local search.
-- source:
--   Wu–Friggstad, Facility Location with Customer Incompatibilities (STOC 2027 submission #664), Theorem 3 (printed p.4) and §2–3; §1.2

import Definitions.hex_14.hex_3e.Def_FacilityIncompatibilities_UniformMatroid_LSAlgo
set_option autoImplicit false

open FacilityIncompatibilities.UniformMatroid

namespace FacilityIncompatibilities.UniformMatroid.LS

theorem init_glue (a b Kc : ℕ) (E : EncodedInstance) (M : Matroid (Fin E.n))
    (hV : (E.toInstance M).Valid) (hF : (E.toInstance M).IsFeasible Finset.univ) :
    feasSig (initFromInput a b Kc (encode E)).1
        (evalCand M (initFromInput a b Kc (encode E)).1 (List.replicate E.m true)).1 = true ∧
      score a b (initFromInput a b Kc (encode E)).1 (List.replicate E.m true)
          (evalCand M (initFromInput a b Kc (encode E)).1 (List.replicate E.m true)).1 ≤
        b * (initFromInput a b Kc (encode E)).1.dist.sum +
          a * (initFromInput a b Kc (encode E)).1.F0 * E.m := by sorry

end FacilityIncompatibilities.UniformMatroid.LS
