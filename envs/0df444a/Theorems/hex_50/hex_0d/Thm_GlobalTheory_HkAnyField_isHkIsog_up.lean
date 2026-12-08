-- Prove2me | Theorems.hex_50.hex_0d.Thm_GlobalTheory_HkAnyField_isHkIsog_up
-- name    : GlobalTheory.HkAnyField.isHkIsog_up
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:58:02.923925+00:00
-- url     : https://prove2.me/theorems/500df7fb-fe15-5e4b-91ce-095b1213fa31
-- title:
--   Hk Any Field: is Hk Isog up
-- statement:
--   The Hk Any Field construction uses the is Hk Isog up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeFrameIntAnyField.lean#L140-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeFrameIntAnyField.lean#L140-L214

import Mathlib
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_f4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnitNatCastUp
import Definitions.hex_df.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearHeckeIsogenyInverseUpToPSq
import Definitions.hex_41.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFibreMapBaseChangeAndIsogenyPairIff
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_92.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransportStatement
import Definitions.hex_8a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeSetDescends
import Definitions.hex_9a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PowEqOneOfLocalLift
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_66.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsLiftPt
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeFrameIntAnyField
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_2d.hex_f7.Thm_GlobalTheory_HkIntegral_HkOver_up
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HkAnyField
open GlobalTheory.FlagTan GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot39 GlobalTheory.HkIntegral
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {P : Ideal (𝓞 E)} {p i : ℕ}
variable {K L : Type} [Field K] [Field L] (φ : K →+* L)
variable {φ} {x x' : Sp K ⟶ Xo.X} {w w' : Sp L ⟶ Xo.X}
variable [IsAlgClosed K]
variable [IsAlgClosed L]

theorem GlobalTheory.HkAnyField.isHkIsog_up (hP : IsHeckePrime H l P p) (hw : w = spMap φ ≫ x)
    {C : Subgroup (Over.mk w ⟶ Xo.univ.t.G)} (hC : Xo.univ.t.HeckeKer (Over.mk w) Dw P p i C)
    {f : Fib Xo x ⟶ Fib Xo x'} {ψp : (Over.mk x ⟶ Xo.univ.t.G) →* (Over.mk x' ⟶ Xo.univ.t.G)}
    (h : IsHkIsog p x x' (C.comap (up φ hw)) f.left ψp) {g : Fib Xo w ⟶ Fib Xo w'} {g' : Fib Xo w' ⟶ Fib Xo w}
    (hg : IsBC φ f g) (hgg : IsPair (p ^ 2) g g') : ∃ χp, IsHkIsog p w w' C g.left χp := by sorry
