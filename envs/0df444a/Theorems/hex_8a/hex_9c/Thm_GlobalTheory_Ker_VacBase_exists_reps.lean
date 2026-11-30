-- Prove2me | Theorems.hex_8a.hex_9c.Thm_GlobalTheory_Ker_VacBase_exists_reps
-- name    : GlobalTheory.Ker.VacBase.exists_reps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:13:11.976556+00:00
-- url     : https://prove2.me/theorems/8a9c0272-4c72-5387-af74-e54d2dd63dba
-- title:
--   Vac Base: exists reps
-- statement:
--   The Vac Base construction uses the exists reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/NsmulMemHatA.lean#L18-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/NsmulMemHatA.lean#L18-L50

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_14.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatOEqHatA
import Definitions.hex_12.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_NsmulMemHatA
import Theorems.hex_cd.hex_7f.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_exists_reps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.VacBase

theorem GlobalTheory.Ker.VacBase.exists_reps {G H : Type} [AddCommGroup G] [AddCommGroup H] (A B : AddSubgroup G) (A₀ : AddSubgroup H)
    (hfg : A₀.FG) (φ : H →+ G) (hφ : ∀ y ∈ A₀, φ y ∈ A) (hs : ∀ u ∈ A, ∃ y ∈ A₀, u - φ y ∈ B) (k : ℕ)
    (hN : ∀ u ∈ A, (2 * k + 1) • u ∈ B) :
    ∃ Ys : Finset G, (∀ y ∈ Ys, ∃ u ∈ A, y = 2 • u) ∧ ∀ u ∈ A, ∃! y, y ∈ Ys ∧ u - y ∈ B := by sorry
