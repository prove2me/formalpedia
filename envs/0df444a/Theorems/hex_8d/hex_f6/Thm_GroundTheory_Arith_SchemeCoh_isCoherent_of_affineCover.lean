-- Prove2me | Theorems.hex_8d.hex_f6.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_of_affineCover
-- name    : GroundTheory.Arith.SchemeCoh.isCoherent_of_affineCover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T07:56:12.14661+00:00
-- url     : https://prove2.me/theorems/8df619bc-5045-50f1-b61a-eb9a4882db4c
-- title:
--   Scheme Coh: is Coherent of affine Cover
-- statement:
--   The Scheme Coh construction uses the is Coherent of affine Cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/QcohLocal.lean#L336-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/QcohLocal.lean#L336-L358

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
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
variable {X : Scheme.{u}}

theorem GroundTheory.Arith.SchemeCoh.isCoherent_of_affineCover (F : X.Modules) [F.IsQuasicoherent] {ι : Type u}
    (V : ι → X.Opens) (hV : ∀ i, IsAffineOpen (V i)) (hcov : iSup V = ⊤)
    (hfin : ∀ i, Module.Finite Γ(X, V i) Γ(F, V i)) : IsCoherent F := by sorry
