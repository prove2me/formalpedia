-- Prove2me | Theorems.hex_79.hex_1e.Thm_P2M_GroundTheory_Arith_SchemeCoh_ChowGraph_g_restrict__U_19ff9f3e42dc
-- name    : P2M_GroundTheory_Arith_SchemeCoh_ChowGraph_g_restrict__U_19ff9f3e42dc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:19.684223+00:00
-- url     : https://prove2.me/theorems/791e612a-6825-5aef-9cd3-c8a74f4ca487
-- title:
--   P2 M Ground Theory Arith Scheme Coh Chow Graph g restrict  U 19ff9f3e42dc: P2 M Ground Theory Arith Scheme Coh Chow Graph g restrict  U 19ff9f3e42dc
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh Chow Graph g restrict  U 19ff9f3e42dc construction uses the P2 M Ground Theory Arith Scheme Coh Chow Graph g restrict  U 19ff9f3e42dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowGraph.lean#L108-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowGraph.lean#L108-L117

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
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)]

theorem P2M_GroundTheory_Arith_SchemeCoh_ChowGraph_g_restrict__U_19ff9f3e42dc (i : Fin (k + 1)) :
    (g s n U c hc ∣_ (pullback.fst s (ProjSpace.mpStr A k n) ⁻¹ᵁ U i)) ≫ αU s n U i =
      (g s n U c hc ∣_ (pullback.fst s (ProjSpace.mpStr A k n) ⁻¹ᵁ U i)) ≫ βU s n U c i := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«ChowGraph».«g_restrict_αU» := P2M_GroundTheory_Arith_SchemeCoh_ChowGraph_g_restrict__U_19ff9f3e42dc
