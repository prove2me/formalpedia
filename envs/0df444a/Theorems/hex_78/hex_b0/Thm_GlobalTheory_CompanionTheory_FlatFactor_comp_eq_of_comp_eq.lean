-- Prove2me | Theorems.hex_78.hex_b0.Thm_GlobalTheory_CompanionTheory_FlatFactor_comp_eq_of_comp_eq
-- name    : GlobalTheory.CompanionTheory.FlatFactor.comp_eq_of_comp_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:40:16.320975+00:00
-- url     : https://prove2.me/theorems/78b0e615-b4cd-5ac5-b90f-78e7d4bc87cc
-- title:
--   Flat Factor: comp eq of comp eq
-- statement:
--   The Flat Factor construction uses the comp eq of comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorThroughFiniteFlat.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorThroughFiniteFlat.lean#L29-L38

import Mathlib
import Definitions.hex_e9.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZarhinDualPolarisation_FlatFiniteFibres_FlatOfFibresFinite
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_e7.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorThroughFiniteFlat
import Theorems.hex_9a.hex_99.Thm_GlobalTheory_ObjDescent_comp_eq_of_comp_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Chart (sp)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlatFactor

theorem GlobalTheory.CompanionTheory.FlatFactor.comp_eq_of_comp_eq {R : Type} [CommRing R] {A B A' : Over (Sp R)} [GrpObj A] [GrpObj B] [GrpObj A']
    (l : A ⟶ B) (f : A ⟶ A') [IsMonHom l] [IsMonHom f]
    (hk : ∀ (S : Type) [CommRing S] [Algebra R S] (z : sp (R₀ := R) S ⟶ A), z ≫ l = 1 → z ≫ f = 1)
    {W : Over (Sp R)} (a b : W ⟶ A) (h : a ≫ l = b ≫ l) : a ≫ f = b ≫ f := by sorry
