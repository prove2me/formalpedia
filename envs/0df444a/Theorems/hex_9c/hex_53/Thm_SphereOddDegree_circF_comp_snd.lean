-- Prove2me | Theorems.hex_9c.hex_53.Thm_SphereOddDegree_circF_comp_snd
-- name    : SphereOddDegree.circF_comp_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:19:13.154741+00:00
-- url     : https://prove2.me/theorems/9c53a247-8eff-510e-9837-ff0cc2a01d95
-- title:
--   Sphere Odd Degree: circ F comp snd
-- statement:
--   The Sphere Odd Degree construction uses the circ F comp snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SphereHomologyS1BaseMV.lean#L190-L193
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SphereHomologyS1BaseMV.lean#L190-L193

import Definitions.hex_7a.hex_cf.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereHomologyMVStep
import Definitions.hex_ae.hex_02.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0PathConnected
import Definitions.hex_5b.hex_c2.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietoris
import Mathlib
import Definitions.hex_c0.hex_d9.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereHomologyS1BaseMV
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open CategoryTheory AlgebraicTopology Limits TopologicalSpace
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.circF_comp_snd :
    (mvShortComplex ℤ circU circV circUV_top).f ≫ biprod.snd
      = -(mvInclUV_V ℤ circU circV) := by sorry
