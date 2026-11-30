-- Prove2me | Theorems.hex_50.hex_f4.Thm_PositivityTheory_Xgn_FunctionDerivativeEndomorphism_valAt_comp
-- name    : PositivityTheory.Xgn.FunctionDerivativeEndomorphism.valAt_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:56:47.951425+00:00
-- url     : https://prove2.me/theorems/50f4b30a-962d-5cc8-add2-bca28233f102
-- title:
--   Function Derivative Endomorphism: val At comp
-- statement:
--   The Function Derivative Endomorphism construction uses the val At comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/IsDerAtOneCompOfIsDiffOf.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/IsDerAtOneCompOfIsDiffOf.lean#L12-L17

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_eb.hex_4b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAtOneCompOfIsDiffOf
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FunctionDerivativeEndomorphism

theorem PositivityTheory.Xgn.FunctionDerivativeEndomorphism.valAt_comp {B : Type} [CommRing B] {X Y : Scheme.{0}} (v : Spec (CommRingCat.of B) ⟶ X) (F : X ⟶ Y)
    (s : Γ(Y, ⊤)) :
    BT.valAt v ⊤ le_top ((F.appLE ⊤ ⊤ le_top).hom s) = BT.valAt (v ≫ F) ⊤ le_top s := by sorry
