-- Prove2me | Theorems.hex_9f.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_PackEx_qhom_eq_one_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.PackEx.qhom_eq_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:07:51.114501+00:00
-- url     : https://prove2.me/theorems/9f55bc3a-4291-5b75-a479-9738efc88689
-- title:
--   Pack Ex: qhom eq one iff
-- statement:
--   The Pack Ex construction uses the qhom eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeHeight.lean#L59-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeHeight.lean#L59-L76

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_98.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HTChartExistsHoldsStatement
import Definitions.hex_f1.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeTorsionStatement
import Definitions.hex_8c.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelActionSubalgebraStatement
import Definitions.hex_9a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticeBaseChangeStatement
import Definitions.hex_21.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionInjectiveSubalgebraStatement
import Definitions.hex_26.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeHeight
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.PackEx

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.PackEx.qhom_eq_one_iff (E : Type) [Field E] [NumberField E] (N n : ℕ) (y : Fin N → 𝓞 E) :
    qhom (E := E) N n (Multiplicative.ofAdd y) = 1 ↔ ∃ y', y = n • y' := by sorry
