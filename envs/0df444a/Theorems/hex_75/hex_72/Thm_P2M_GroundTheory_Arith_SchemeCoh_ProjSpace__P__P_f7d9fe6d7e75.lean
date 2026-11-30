-- Prove2me | Theorems.hex_75.hex_72.Thm_P2M_GroundTheory_Arith_SchemeCoh_ProjSpace__P__P_f7d9fe6d7e75
-- name    : P2M_GroundTheory_Arith_SchemeCoh_ProjSpace__P__P_f7d9fe6d7e75
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:23.385911+00:00
-- url     : https://prove2.me/theorems/75723ff9-f00e-51b8-b183-1289bb35ec37
-- title:
--   P2 M Ground Theory Arith Scheme Coh Proj Space  P  P f7d9fe6d7e75: P2 M Ground Theory Arith Scheme Coh Proj Space  P  P f7d9fe6d7e75
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh Proj Space  P  P f7d9fe6d7e75 construction uses the P2 M Ground Theory Arith Scheme Coh Proj Space  P  P f7d9fe6d7e75 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/SerrePAux.lean#L188-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/SerrePAux.lean#L188-L193

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}

theorem P2M_GroundTheory_Arith_SchemeCoh_ProjSpace__P__P_f7d9fe6d7e75 {I : Type u} [DecidableEq I] (i j : I) :
    ιP (A := A) (n := n) j ≫ πP i = if j = i then 𝟙 _ else 0 := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«ProjSpace».«ιP_πP» := P2M_GroundTheory_Arith_SchemeCoh_ProjSpace__P__P_f7d9fe6d7e75
