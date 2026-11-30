-- Prove2me | Theorems.hex_a2.hex_a5.Thm_GroundTheory_Global_ffCongr_ffMap_eq_galFF
-- name    : GroundTheory.Global.ffCongr_ffMap_eq_galFF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:42:06.633804+00:00
-- url     : https://prove2.me/theorems/a2a5856f-8f35-5e0b-90b3-110b8a4a8003
-- title:
--   Global: ff Congr ff Map eq gal FF
-- statement:
--   The Global construction uses the ff Congr ff Map eq gal FF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeGalois.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeGalois.lean#L30-L43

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
variable (E)

theorem GroundTheory.Global.ffCongr_ffMap_eq_galFF (g : Ω ≃ₐ[F] Ω) (f : (E.baseChange Ω).toAffine.FunctionField) :
    ffCongr (baseChange_map_algEquiv E g) (ffMap (g : Ω →+* Ω) (E.baseChange Ω) f) =
      galFF E g f := by sorry
