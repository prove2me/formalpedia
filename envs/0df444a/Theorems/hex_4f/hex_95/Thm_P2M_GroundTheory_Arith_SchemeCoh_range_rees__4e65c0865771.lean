-- Prove2me | Theorems.hex_4f.hex_95.Thm_P2M_GroundTheory_Arith_SchemeCoh_range_rees__4e65c0865771
-- name    : P2M_GroundTheory_Arith_SchemeCoh_range_rees__4e65c0865771
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:07:43.242325+00:00
-- url     : https://prove2.me/theorems/4f95583a-5c42-5207-857f-1ea0ea7f6c19
-- title:
--   P2 M Ground Theory Arith Scheme Coh range rees  4e65c0865771: P2 M Ground Theory Arith Scheme Coh range rees  4e65c0865771
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh range rees  4e65c0865771 construction uses the P2 M Ground Theory Arith Scheme Coh range rees  4e65c0865771 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalBounds.lean#L82-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalBounds.lean#L82-L100

import Mathlib
import Definitions.hex_1f.hex_62.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCechSmul
import Definitions.hex_85.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalAlgebra
import Definitions.hex_2e.hex_ca.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalBounds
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver reesCechModule
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules} [F.IsQuasicoherent] (hF : IsCoherent F)
  {ι : Type u} (𝔘 : ι → X.Opens)
  (hU : ∀ (m : ℕ) (t : Fin (m + 1) → ι), IsAffineOpen (⨅ a, 𝔘 (t a))) [Finite ι] (p : ℕ)

theorem P2M_GroundTheory_Arith_SchemeCoh_range_rees__4e65c0865771 :
    LinearMap.range (reesΦ I hF 𝔘 hU p) = reesFiltration I (smul_cechK_le I 𝔘 p (F := F)) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«range_reesΦ» := P2M_GroundTheory_Arith_SchemeCoh_range_rees__4e65c0865771
