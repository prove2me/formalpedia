-- Prove2me | Theorems.hex_4c.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_section_dvd_of_torsVal
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.Reg.section_dvd_of_torsVal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:57:06.117792+00:00
-- url     : https://prove2.me/theorems/4c606450-735a-5b8f-9796-9c50c1fa5068
-- title:
--   Reg: section dvd of tors Val
-- statement:
--   The Reg construction uses the section dvd of tors Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionDivisibleByDenominator.lean#L161-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionDivisibleByDenominator.lean#L161-L190

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_be.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChangeStatement
import Definitions.hex_11.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TopLeOfClosedPoint
import Definitions.hex_91.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIdealExtensionLocalDomainStatement
import Definitions.hex_28.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GroupSchemeIntegralNoetherianStatement
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleSectionDivisibleStatement
import Definitions.hex_b8.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointValuationRingLiftStatement
import Definitions.hex_87.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicPointOverNumberFieldStatement
import Definitions.hex_14.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointLineBundleUnitStatement
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_55.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionDivisibleByDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Reg

theorem GlobalTheory.CompanionTheory.Ar.Sl.Reg.section_dvd_of_torsVal : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (n : ℕ) (s : Out.H0 D.t.PP.L n) (d : 𝓞 L), d ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (c : 𝓞 L →+* K) (y : Over.mk (spMap c) ⟶ D.t.G) (N : ℕ) (T : K), TorsVal D.t.PP s y N T → IsIntegral ℤ (T / c d ^ (N ^ 2))) → ∃ s' : Out.H0 D.t.PP.L n, ∀ j, s.f j = constFn D.t.G.hom _ d * s'.f j := by sorry
