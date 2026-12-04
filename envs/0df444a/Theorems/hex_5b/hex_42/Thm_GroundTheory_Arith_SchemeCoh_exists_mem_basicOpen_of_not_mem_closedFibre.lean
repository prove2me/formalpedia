-- Prove2me | Theorems.hex_5b.hex_42.Thm_GroundTheory_Arith_SchemeCoh_exists_mem_basicOpen_of_not_mem_closedFibre
-- name    : GroundTheory.Arith.SchemeCoh.exists_mem_basicOpen_of_not_mem_closedFibre
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:35.614479+00:00
-- url     : https://prove2.me/theorems/5b429ec4-a0e0-54e9-8f2f-9d615668d0eb
-- title:
--   Scheme Coh: exists mem basic Open of not mem closed Fibre
-- statement:
--   The Scheme Coh construction uses the exists mem basic Open of not mem closed Fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ZariskiLocal.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ZariskiLocal.lean#L36-L45

import Mathlib
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
import Definitions.hex_75.hex_27.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalLimit
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_9c.hex_b9.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasExtInstances
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits IsLocalRing MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (X : Scheme.{u})
  [X.Over (Spec (.of A))]
variable {X}
omit [IsNoetherianRing A]

theorem GroundTheory.Arith.SchemeCoh.exists_mem_basicOpen_of_not_mem_closedFibre {x : X} (hx : x ∉ closedFibre (A := A) X) :
    ∃ a ∈ maximalIdeal A, x ∈ X.basicOpen (algebraMap A Γ(X, ⊤) a) := by sorry
