-- Prove2me | Theorems.hex_d4.hex_99.Thm_GroundTheory_Arith_SchemeCoh_ChowGraph_isClosedImmersion_q
-- name    : GroundTheory.Arith.SchemeCoh.ChowGraph.isClosedImmersion_q
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:43:30.226136+00:00
-- url     : https://prove2.me/theorems/d499f81f-c68d-5674-a679-6cf4acfdf407
-- title:
--   Chow Graph: is Closed Immersion q
-- statement:
--   The Chow Graph construction uses the is Closed Immersion q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowGraph.lean#L308-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowGraph.lean#L308-L331

import Mathlib
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
import Definitions.hex_c3.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SchemeImage
import Definitions.hex_1a.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowGraph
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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ChowGraph
variable {A : Type u} [CommRing A] {X : Scheme.{u}} (s : X ⟶ Spec (.of A))
  {k : ℕ} (n : Fin (k + 1) → ℕ) (U : Fin (k + 1) → X.Opens)
  (c : ∀ i, (U i).toScheme ⟶ (ProjSpace.stdOpen A (n i) 0).toScheme)
  (hc : ∀ i, c i ≫ (ProjSpace.stdOpen A (n i) 0).ι ≫ ProjSpace.toSpecBase A (n i) = (U i).ι ≫ s)
variable [IsProper (ProjSpace.mpStr A k n)]
variable [QuasiCompact (g s n U c hc)]

theorem GroundTheory.Arith.SchemeCoh.ChowGraph.isClosedImmersion_q [IsProper s] (hU : iSup U = ⊤) [∀ i, IsClosedImmersion (c i)] :
    IsClosedImmersion (q s n U c hc) := by sorry
