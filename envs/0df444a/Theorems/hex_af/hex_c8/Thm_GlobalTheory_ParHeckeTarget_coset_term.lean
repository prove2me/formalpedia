-- Prove2me | Theorems.hex_af.hex_c8.Thm_GlobalTheory_ParHeckeTarget_coset_term
-- name    : GlobalTheory.ParHeckeTarget.coset_term
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:56.100728+00:00
-- url     : https://prove2.me/theorems/afc81c43-a1a9-5366-8958-ac39d6279156
-- title:
--   Par Hecke Target: coset term
-- statement:
--   The Par Hecke Target construction uses the coset term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricHeckeSumTermAtCoset.lean#L70-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricHeckeSumTermAtCoset.lean#L70-L102

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Definitions.hex_8a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricHeckeSumTermAtCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeTarget
open GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D D' : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
open Classical

theorem GlobalTheory.ParHeckeTarget.coset_term : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (A D D' : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D'] (ϖ : kˣ), valuation k (ϖ : k) = uniformizer k → ∀ (ξ : kˣ →* ℂˣ), IsTame ξ → ∀ (s : Finset D') (j : GL (A ⊕ D') k), j ∈ parahoric k A D' → ∀ d : kˣ, (d : k) = j.1.toBlocks₂₂.det → ∀ x : Matrix (A ⊕ D') (A ⊕ D) k, (InSupp (((j * mtor ϖ (indic s))⁻¹).1 * x) → ((ξ d * (ξ (GeneralLinearGroup.det j))⁻¹ : ℂˣ) : ℂ) * datum ξ (((j * mtor ϖ (indic s))⁻¹).1 * x) = datum ξ x) ∧ (¬ InSupp (((j * mtor ϖ (indic s))⁻¹).1 * x) → datum ξ (((j * mtor ϖ (indic s))⁻¹).1 * x) = 0) := by sorry
