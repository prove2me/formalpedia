-- Prove2me | Theorems.hex_6a.hex_7d.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_top_8c5f0182697d
-- name    : P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_top_8c5f0182697d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:31:42.689555+00:00
-- url     : https://prove2.me/theorems/6a7dc937-6277-5e52-bebb-e197fcd3d75c
-- title:
--   P2 M Ground Theory Arith Scheme Coh surjective cokernel   app top 8c5f0182697d: P2 M Ground Theory Arith Scheme Coh surjective cokernel   app top 8c5f0182697d
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh surjective cokernel   app top 8c5f0182697d construction uses the P2 M Ground Theory Arith Scheme Coh surjective cokernel   app top 8c5f0182697d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CokernelCoherent.lean#L43-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CokernelCoherent.lean#L43-L66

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

theorem P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_top_8c5f0182697d [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Function.Surjective ((cokernel.π ψ).app ⊤) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«surjective_cokernel_π_app_top» := P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_top_8c5f0182697d
