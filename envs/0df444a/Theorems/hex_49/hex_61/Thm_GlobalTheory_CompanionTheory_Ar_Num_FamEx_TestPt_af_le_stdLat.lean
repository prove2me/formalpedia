-- Prove2me | Theorems.hex_49.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_TestPt_af_le_stdLat
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt.af_le_stdLat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:00:39.853244+00:00
-- url     : https://prove2.me/theorems/4961c174-828d-5b02-bf5f-ecd1203b9272
-- title:
--   Test Pt: af le std Lat
-- statement:
--   The Test Pt construction uses the af le std Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/OrdinaryCurveHodgePrime.lean#L27-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/OrdinaryCurveHodgePrime.lean#L27-L51

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_b0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeGlobalRelayStatement
import Definitions.hex_7f.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelHodgeRelayStatement
import Definitions.hex_59.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeTotalStatement
import Definitions.hex_4b.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartDThSqIdealMemAndSmulMemAndEigMemSqIdealStatement
import Definitions.hex_2a.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeTotalStatement
import Definitions.hex_ba.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeEstimateStatement
import Definitions.hex_88.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrdinaryCurveModelRelayStatement
import Definitions.hex_42.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBaseChangeLargerRingHoldsStatement
import Definitions.hex_a9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemFirstLatticeIff
import Definitions.hex_eb.hex_39.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBase
import Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
import Definitions.hex_a8.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeKernelImageLatticeStatement
import Definitions.hex_7c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AbelianFactorTightFieldActionStatement
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_QuotientZarhinHodgeTateSubquotientStatement
import Definitions.hex_4d.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrdinaryCurveHodgePrime
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt.af_le_stdLat {o C : Type} [CommRing o] [Field C] [Algebra o C] (RC : Subalgebra o C) {F : Type} [Zero F] [One F]
    [DecidableEq F] [Fintype F] (h01 : (0 : F) ≠ 1) {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData C F n Sg r s) (p : ℕ)
    (hM : D.M ≤ stdLat RC _) (χ : F → C) (h0 : χ 0 = 0) (h1 : χ 1 = 1) : D.af RC p χ ≤ stdLat RC _ := by sorry
