-- Prove2me | Theorems.hex_77.hex_16.Thm_PositivityTheory_Xgn_TestOrderSections_exists_hopf
-- name    : PositivityTheory.Xgn.TestOrderSections.exists_hopf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:04:25.937325+00:00
-- url     : https://prove2.me/theorems/77169ac7-7758-5f10-8ceb-4438cac433ca
-- title:
--   Test Order Sections: exists hopf
-- statement:
--   The Test Order Sections construction uses the exists hopf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TestOrderSections.lean#L60-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TestOrderSections.lean#L60-L120

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHoldsStatement
import Definitions.hex_0d.hex_da.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsIntegrallyClosedOfDenom
import Definitions.hex_6a.hex_05.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderRetractRestrictionStatement
import Definitions.hex_6d.hex_71.Def_ReciprocityTheory_DualLattices_ExistsSmulMemOfMemSpan
import Definitions.hex_a0.hex_9a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FunctionFamilyIdempotent
import Definitions.hex_5d.hex_c8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestOrderSections
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestOrderSections
open ReciprocityTheory.PGsh.L2
variable {R : Type} [CommRing R] {C : Type} [Field C] {RC : Type} [CommRing RC] [Algebra RC C]
variable {N : Type} [AddCommGroup N]

theorem PositivityTheory.Xgn.TestOrderSections.exists_hopf [Fintype N] [DecidableEq N] [IsDomain RC] [ValuationRing RC] [IsFractionRing RC C]
    (φ : R →+* C) (hinj : Function.Injective φ) (hφ : ∀ r, ∃ s : RC, algebraMap RC C s = φ r)
    {A : Subalgebra R (Multiplicative N → R)} (hA : IsHopfOrder A) :
    ∃ AA : HopfOrder (C := C) RC N, AA.carrier = extSp RC φ A := by sorry
