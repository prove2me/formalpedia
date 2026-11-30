-- Prove2me | Theorems.hex_6e.hex_cd.Thm_GlobalTheory_T_curve_hom_ext_of_derivative_lieBasis
-- name    : GlobalTheory.T.curve_hom_ext_of_derivative_lieBasis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:28:00.356796+00:00
-- url     : https://prove2.me/theorems/6ecd4f43-0927-4260-b3ec-dd211618b578
-- title:
--   T: curve hom ext of derivative lie Basis
-- statement:
--   The T construction uses the curve hom ext of derivative lie Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CurveHomExtOfDerivativeLieBasisStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CurveHomExtOfDerivativeLieBasisStatement.lean#L8-L9

import Mathlib
import Definitions.hex_21.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CurveHomExtOfDerivativeLieBasis
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_86.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CurveHomExtOfDerivativeLieBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane

theorem GlobalTheory.T.curve_hom_ext_of_derivative_lieBasis : ThetaUnifAV → Out.PolBaseChangeSt → ∀ (k : Type) [Field k] (s : k →+* ℂ) (P Q : Out.PolAV (Sp k)) (v : epsR k ⟶ P.A) (f f' : P.A ⟶ Q.A), (∀ (R' : Type) [CommRing R'] (f' : k →+* R') (P' : Out.PolAV (Sp R')) (φ' : P'.A.left ⟶ P.A.left) (v' : epsR R' ⟶ P'.A), IsPolFibre f' P P' φ' → IsVecOver f' φ' v v' → IsLieBasis ![v']) → IsMonHom f → IsMonHom f' → v ≫ f = v ≫ f' → f = f' := by sorry
