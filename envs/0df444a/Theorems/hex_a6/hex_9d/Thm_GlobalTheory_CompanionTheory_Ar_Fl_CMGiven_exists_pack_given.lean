-- Prove2me | Theorems.hex_a6.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Fl_CMGiven_exists_pack_given
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.CMGiven.exists_pack_given
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:44:16.358954+00:00
-- url     : https://prove2.me/theorems/a69df188-e1e4-5fc6-a2e2-14b6633afc03
-- title:
--   CMGiven: exists pack given
-- statement:
--   The CMGiven construction uses the exists pack given property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmPeriodAlgebraic.lean#L71-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmPeriodAlgebraic.lean#L71-L201

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_f2.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyPurePeriodsSpanStatement
import Definitions.hex_7a.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodsSpanPureDecompositionStatement
import Definitions.hex_f3.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodReductionModelCmPeriodFibre
import Definitions.hex_05.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmExistsClosed
import Definitions.hex_d5.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPeriodAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CM.PeriodModel GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.CMGiven
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Fl.CMGiven.exists_pack_given : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n) (Z : ∀ b : Bool, Curve0 H (sgnRt H b)) (P : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty P) (n : ℕ) (k : IntermediateField ℚ ℂ), FiniteDimensional ℚ k → 0 < n → (∀ y : (FU.Di i).La, ∃ a ∈ PureType.lat hP (sgnRt H true), ∃ b ∈ PureType.lat hP (sgnRt H false), n • y = a + b) → ∃ X : CMPack Z c FU i hP, k ≤ X.K := by sorry
