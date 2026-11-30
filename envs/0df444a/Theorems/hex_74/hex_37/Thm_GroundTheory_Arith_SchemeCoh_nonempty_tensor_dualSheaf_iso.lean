-- Prove2me | Theorems.hex_74.hex_37.Thm_GroundTheory_Arith_SchemeCoh_nonempty_tensor_dualSheaf_iso
-- name    : GroundTheory.Arith.SchemeCoh.nonempty_tensor_dualSheaf_iso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:30.197375+00:00
-- url     : https://prove2.me/theorems/74370622-fee1-5fdd-9bed-c2804061f839
-- title:
--   Scheme Coh: nonempty tensor dual Sheaf iso
-- statement:
--   The Scheme Coh construction uses the nonempty tensor dual Sheaf iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveCanonical.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveCanonical.lean#L37-L44

import Mathlib
import Definitions.hex_9d.hex_c3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveDivisors
import Definitions.hex_fb.hex_75.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveProper
import Definitions.hex_57.hex_97.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorTensor
import Definitions.hex_05.hex_82.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorInvertible
import Definitions.hex_d8.hex_bb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorPicard
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_c8.hex_01.Def_GroundTheory_FunctionField_WeilDifferential
import Definitions.hex_27.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCanonical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Order Topology Module MonoidalCategory
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open GroundTheory.FunctionField
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsNoetherian X] [IsLocallyFactorial X] [IsProper (X ↘ Spec (.of k))]
  [IsFunctionField k X.functionField]
omit [IsProper (X ↘ Spec (.of k))] [IsFunctionField k X.functionField]

theorem GroundTheory.Arith.SchemeCoh.nonempty_tensor_dualSheaf_iso (D : WeilDivisor X) {L : X.Modules}
    (hL : IsInvertibleSheaf L) {E : WeilDivisor X} (e : L ≅ divisorSheaf E) :
    Nonempty (divisorSheaf D ⊗ dualSheaf L ≅ divisorSheaf (D - E)) := by sorry
