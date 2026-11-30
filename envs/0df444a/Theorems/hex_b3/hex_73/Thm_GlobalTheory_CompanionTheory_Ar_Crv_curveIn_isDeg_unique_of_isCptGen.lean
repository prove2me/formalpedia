-- Prove2me | Theorems.hex_b3.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Crv_curveIn_isDeg_unique_of_isCptGen
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.curveIn_isDeg_unique_of_isCptGen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:46:12.77275+00:00
-- url     : https://prove2.me/theorems/b3731661-ef32-5165-86f0-99e9df1608c2
-- title:
--   Crv: curve In is Deg unique of is Cpt Gen
-- statement:
--   The Crv construction uses the curve In is Deg unique of is Cpt Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CurveDegreeUnique.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CurveDegreeUnique.lean#L11-L12

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_71.hex_5c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChIsDeg
import Definitions.hex_30.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveDegreeUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv

theorem GlobalTheory.CompanionTheory.Ar.Crv.curveIn_isDeg_unique_of_isCptGen : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Field K] (C : ACurve K) (z : Spec (CommRingCat.of K) ⟶ X) (Y : CurveIn C z) (Λ : Lat ξ Ω) (n n' : ℤ), IsCptGen ξ → Y.IsDeg Λ n → Y.IsDeg Λ n' → n = n' := by sorry
