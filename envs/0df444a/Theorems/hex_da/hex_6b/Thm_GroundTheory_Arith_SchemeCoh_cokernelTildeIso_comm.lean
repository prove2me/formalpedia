-- Prove2me | Theorems.hex_da.hex_6b.Thm_GroundTheory_Arith_SchemeCoh_cokernelTildeIso_comm
-- name    : GroundTheory.Arith.SchemeCoh.cokernelTildeIso_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:19:12.858488+00:00
-- url     : https://prove2.me/theorems/da6b1dd0-bfd1-54c5-aa4b-c0f72e5b04f0
-- title:
--   Scheme Coh: cokernel Tilde Iso comm
-- statement:
--   The Scheme Coh construction uses the cokernel Tilde Iso comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CokernelCoherent.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CokernelCoherent.lean#L25-L35

import Mathlib
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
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
variable {R : CommRingCat.{u}} {M N : (Spec (.of R)).Modules} (ψ : M ⟶ N)

theorem GroundTheory.Arith.SchemeCoh.cokernelTildeIso_comm (hM : IsIso M.fromTildeΓ) (hN : IsIso N.fromTildeΓ) :
    (tilde.functor R).map (cokernel.π (moduleSpecΓFunctor.map ψ)) ≫
      (cokernelTildeIso ψ hM hN).hom = N.fromTildeΓ ≫ cokernel.π ψ := by sorry
