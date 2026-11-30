-- Prove2me | Theorems.hex_ba.hex_4c.Thm_GroundTheory_Arith_SchemeCoh_tensorEquivOfInvertible_functor
-- name    : GroundTheory.Arith.SchemeCoh.tensorEquivOfInvertible_functor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:00:38.685395+00:00
-- url     : https://prove2.me/theorems/ba4c2d3d-cc7f-546b-b74f-0eac9f92ed25
-- title:
--   Scheme Coh: tensor Equiv Of Invertible functor
-- statement:
--   The Scheme Coh construction uses the tensor Equiv Of Invertible functor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/IsQuasicoherentTensorOfInvertible.lean#L189-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/IsQuasicoherentTensorOfInvertible.lean#L189-L190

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

theorem GroundTheory.Arith.SchemeCoh.tensorEquivOfInvertible_functor (hL : IsInvertibleSheaf L) :
    (tensorEquivOfInvertible hL).functor = tensorRight L := by sorry
