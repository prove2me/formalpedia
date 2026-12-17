-- Prove2me | Theorems.hex_91.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_Seq_isCp_dvd_sq
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.Seq.isCp_dvd_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:59:12.622363+00:00
-- url     : https://prove2.me/theorems/91390fea-a860-5d76-9e43-057aae292701
-- title:
--   Seq: is Cp dvd sq
-- statement:
--   The Seq construction uses the is Cp dvd sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyModelPrimeDegree.lean#L21-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyModelPrimeDegree.lean#L21-L45

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_5a.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartSequenceHoldsStatement
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverZpOfInFibre
import Definitions.hex_44.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeRelayStatement
import Definitions.hex_a3.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeDegreeStatement
import Definitions.hex_1f.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmEmbeddingConjugateCompatStatement
import Definitions.hex_ca.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeHeightStatement
import Definitions.hex_00.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeValueStatement
import Definitions.hex_ce.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeRelayStatement
import Definitions.hex_54.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeCountStatement
import Definitions.hex_cd.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeChartDualRankBoundStatement
import Definitions.hex_cc.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeDegree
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.Seq

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.Seq.isCp_dvd_sq (Ω : Type) [Field Ω] (A : Subring Ω) (p : ℕ) [hp : Fact p.Prime] (κ : Ω) (hκA : κ ∈ A)
    (hκ : HT.IsCp p κ) : ∃ u ∈ A, (p : Ω) ^ 2 = κ * u := by sorry
