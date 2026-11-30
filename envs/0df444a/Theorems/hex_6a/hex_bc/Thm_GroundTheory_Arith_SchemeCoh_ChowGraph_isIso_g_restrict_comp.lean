-- Prove2me | Theorems.hex_6a.hex_bc.Thm_GroundTheory_Arith_SchemeCoh_ChowGraph_isIso_g_restrict_comp
-- name    : GroundTheory.Arith.SchemeCoh.ChowGraph.isIso_g_restrict_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:43:32.119685+00:00
-- url     : https://prove2.me/theorems/6abc249a-91be-5241-aa40-e98b345e5637
-- title:
--   Chow Graph: is Iso g restrict comp
-- statement:
--   The Chow Graph construction uses the is Iso g restrict comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowGraph.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowGraph.lean#L60-L63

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
omit [IsProper (ProjSpace.mpStr A k n)]

theorem GroundTheory.Arith.SchemeCoh.ChowGraph.isIso_g_restrict_comp : IsIso ((g s n U c hc ∣_ (pullback.fst s (ProjSpace.mpStr A k n) ⁻¹ᵁ W U)) ≫
      (pullback.fst s (ProjSpace.mpStr A k n) ∣_ W U)) := by sorry
