-- Prove2me | Theorems.hex_65.hex_f6.Thm_P2M_GroundTheory_Arith_SchemeCoh_ChowGraph__U__U_over_6b9e07985b51
-- name    : P2M_GroundTheory_Arith_SchemeCoh_ChowGraph__U__U_over_6b9e07985b51
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:14:38.312907+00:00
-- url     : https://prove2.me/theorems/65f6f961-85ba-548c-8feb-d1c13e4bc021
-- title:
--   P2 M Ground Theory Arith Scheme Coh Chow Graph  U  U over 6b9e07985b51: P2 M Ground Theory Arith Scheme Coh Chow Graph  U  U over 6b9e07985b51
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh Chow Graph  U  U over 6b9e07985b51 construction uses the P2 M Ground Theory Arith Scheme Coh Chow Graph  U  U over 6b9e07985b51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowGraph.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ChowGraph.lean#L101-L104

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
include hc

theorem P2M_GroundTheory_Arith_SchemeCoh_ChowGraph__U__U_over_6b9e07985b51 (i : Fin (k + 1)) :
    αU s n U i ≫ ProjSpace.toSpecBase A (n i) = βU s n U c i ≫ ProjSpace.toSpecBase A (n i) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«ChowGraph».«αU_βU_over» := P2M_GroundTheory_Arith_SchemeCoh_ChowGraph__U__U_over_6b9e07985b51
