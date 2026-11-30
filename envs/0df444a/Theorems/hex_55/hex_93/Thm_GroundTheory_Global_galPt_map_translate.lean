-- Prove2me | Theorems.hex_55.hex_93.Thm_GroundTheory_Global_galPt_map_translate
-- name    : GroundTheory.Global.galPt_map_translate
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:42:13.256316+00:00
-- url     : https://prove2.me/theorems/55932544-3020-54ec-ad6c-af0ed16f9f5c
-- title:
--   Global: gal Pt map translate
-- statement:
--   The Global construction uses the gal Pt map translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeGalois.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeGalois.lean#L87-L96

import Mathlib
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]

theorem GroundTheory.Global.galPt_map_translate [IsAlgClosed Ω] [DecidableEq Ω] (g : Ω ≃ₐ[F] Ω)
    (R : (E.baseChange Ω).toAffine.Point)
    (Q : ((E'.baseChange Ω).baseChange (E.baseChange Ω).toAffine.FunctionField).toAffine.Point) :
    galPt E E' g (Point.map (translate (E.baseChange Ω) R) Q) =
      Point.map (translate (E.baseChange Ω) (galPointsHom F Ω E g R)) (galPt E E' g Q) := by sorry
