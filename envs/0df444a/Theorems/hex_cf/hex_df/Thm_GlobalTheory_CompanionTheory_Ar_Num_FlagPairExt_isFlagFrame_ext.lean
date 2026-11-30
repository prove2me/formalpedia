-- Prove2me | Theorems.hex_cf.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagPairExt_isFlagFrame_ext
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt.isFlagFrame_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:26:03.308678+00:00
-- url     : https://prove2.me/theorems/cfdffa77-2b79-5231-8268-860f3a5d146d
-- title:
--   Flag Pair Ext: is Flag Frame ext
-- statement:
--   The Flag Pair Ext construction uses the is Flag Frame ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentValuationFibre.lean#L258-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentValuationFibre.lean#L258-L297

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_f4.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinGradedFrameIff
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_37.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentValuationFibre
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
noncomputable section
variable {O Ω O' Ω' : Type} [CommRing O] [Field Ω] [Algebra O Ω] [CommRing O'] [Algebra O O']
  [Field Ω'] [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω']
  [IsScalarTower O Ω Ω'] {K : Type} [Fintype K] {J : K → Type}
variable {r : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt.isFlagFrame_ext {y : (Σ k, J k) → Ω} (B : ChartBundle O (segreVec y) r (Fin r → Ω))
    (w : Module.Basis (Fin r) Ω (Fin r → Ω)) (b : Fin r → K → ℤ) (h : IsFlagFrame y B w b) :
    IsFlagFrame (bcPt Ω' y) (extBundle O' B) (extBasis Ω' w) b := by sorry
