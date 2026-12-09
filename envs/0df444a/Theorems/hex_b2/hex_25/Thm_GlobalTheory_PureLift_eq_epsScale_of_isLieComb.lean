-- Prove2me | Theorems.hex_b2.hex_25.Thm_GlobalTheory_PureLift_eq_epsScale_of_isLieComb
-- name    : GlobalTheory.PureLift.eq_epsScale_of_isLieComb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T18:09:31.024916+00:00
-- url     : https://prove2.me/theorems/b225657d-9cd1-5137-be52-7815fa8f4a3f
-- title:
--   Pure Lift: eq eps Scale of is Lie Comb
-- statement:
--   The Pure Lift construction uses the eq eps Scale of is Lie Comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmEllipticCurveIsPureHodgeEndomorphismBaseChange.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmEllipticCurveIsPureHodgeEndomorphismBaseChange.lean#L21-L28

import Mathlib
import Definitions.hex_d2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPureBCId
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationCrystalFormPerfectSelfAnnihila
import Definitions.hex_60.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationCrystalFormAdjointConjAction
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_6d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeForm
import Definitions.hex_74.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmEllipticCurveIsPureHodgeEndomorphismBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.PureLift GlobalTheory.DeRham GlobalTheory.Cris GlobalTheory.CatCoh GlobalTheory.GrpTangent
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PureLift

theorem GlobalTheory.PureLift.eq_epsScale_of_isLieComb {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] {c : Fin 1 → R}
    {v : Fin 1 → (epsR R ⟶ A)} {w : epsR R ⟶ A} (h : IsLieComb c v w) : w = epsScale (c 0) ≫ v 0 := by sorry
