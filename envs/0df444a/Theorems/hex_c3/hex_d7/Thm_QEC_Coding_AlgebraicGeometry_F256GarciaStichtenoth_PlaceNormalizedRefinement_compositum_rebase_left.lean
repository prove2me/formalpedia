-- Prove2me | Theorems.hex_c3.hex_d7.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_PlaceNormalizedRefinement_compositum_rebase_left
-- name    : QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.PlaceNormalizedRefinement.compositum_rebase_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T19:22:53.520596+00:00
-- url     : https://prove2.me/theorems/c3d72c44-ae93-42c8-b4a0-03320f027b4b
-- title:
--   Place Normalized Refinement: compositum rebase left
-- statement:
--   One complete pyramid square, returned over its actual left upper base
--   field. This permits the next square to have a different bottom field.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/PlaceRefinement.lean#L88-L97
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/PlaceRefinement.lean#L88-L97

import Definitions.hex_be.hex_7d.Def_QEC_Coding_AlgebraicGeometry_Towers_AmbientPlaceModels
import Definitions.hex_7a.hex_e4.Def_QEC_Coding_AlgebraicGeometry_Towers_RefinementBaseTransport
import Definitions.hex_1a.hex_cd.Def_QEC_Coding_AlgebraicGeometry_Towers_BasicProjectionRefinement
import Definitions.hex_6c.hex_14.Def_QEC_Coding_AlgebraicGeometry_Towers_PlaceRefinement
set_option autoImplicit false
open IntermediateField
open scoped QEC.Coding.AlgebraicGeometry.IntermediateIntegralModels
open scoped QEC.Coding.AlgebraicGeometry.AmbientPlaceModels
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
variable {F E : Type*} [_root_.Field F] [_root_.Field E]
    [Algebra F256 F] [Algebra F256 E] [Algebra F E] [IsScalarTower F256 F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (Q : GlobalPlace F256 E)

theorem QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.PlaceNormalizedRefinement.compositum_rebase_left
    [Finite Q.residueField] {L M : IntermediateField F E}
    (hL : PlaceNormalizedRefinement F Q ⊥ L)
    (hM : PlaceNormalizedRefinement F Q ⊥ M) :
    PlaceNormalizedRefinement L Q ⊥ (IntermediateField.extendScalars
      (show L ≤ L ⊔ M from le_sup_left)) := by sorry
