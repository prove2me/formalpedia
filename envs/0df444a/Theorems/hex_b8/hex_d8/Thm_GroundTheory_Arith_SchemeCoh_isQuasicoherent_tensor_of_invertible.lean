-- Prove2me | Theorems.hex_b8.hex_d8.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_tensor_of_invertible
-- name    : GroundTheory.Arith.SchemeCoh.isQuasicoherent_tensor_of_invertible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T07:57:41.060691+00:00
-- url     : https://prove2.me/theorems/b8d86e1e-75a1-45fb-869e-a7c8a6cdade1
-- title:
--   Scheme Coh: is Quasicoherent tensor of invertible
-- statement:
--   The Scheme Coh construction uses the is Quasicoherent tensor of invertible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/IsQuasicoherentTensorOfInvertible.lean#L213-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/IsQuasicoherentTensorOfInvertible.lean#L213-L228

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_d4.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_IsQuasicoherentTensorOfInvertible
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {M M' L : X.Modules} {U V : X.Opens} {s : ((preMod X).obj L).obj (op U)}

theorem GroundTheory.Arith.SchemeCoh.isQuasicoherent_tensor_of_invertible (M : X.Modules) [M.IsQuasicoherent]
    (hL : IsInvertibleSheaf L) : (M ⊗ L).IsQuasicoherent := by sorry
