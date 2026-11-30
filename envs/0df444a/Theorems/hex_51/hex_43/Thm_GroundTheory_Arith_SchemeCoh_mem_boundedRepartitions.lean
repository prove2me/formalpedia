-- Prove2me | Theorems.hex_51.hex_43.Thm_GroundTheory_Arith_SchemeCoh_mem_boundedRepartitions
-- name    : GroundTheory.Arith.SchemeCoh.mem_boundedRepartitions
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:12:35.366259+00:00
-- url     : https://prove2.me/theorems/514311f6-d83d-4fa2-a905-9a40b0fdbfe2
-- title:
--   Scheme Coh: mem bounded Repartitions
-- statement:
--   The Scheme Coh construction uses the mem bounded Repartitions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/QuotEqZeroOfNotPrimeDivisor.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/QuotEqZeroOfNotPrimeDivisor.lean#L49-L50

import Mathlib
import Definitions.hex_63.hex_d3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomology
import Definitions.hex_1e.hex_9c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_QuotEqZeroOfNotPrimeDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Topology
universe w' u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
variable [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]

theorem GroundTheory.Arith.SchemeCoh.mem_boundedRepartitions (D : WeilDivisor X) (a : repartitions k X) :
    a ∈ boundedRepartitions k D ↔ ∀ Z : PrimeDivisor X, a.1 Z ∈ Z.divisorSubgroup D := by sorry
