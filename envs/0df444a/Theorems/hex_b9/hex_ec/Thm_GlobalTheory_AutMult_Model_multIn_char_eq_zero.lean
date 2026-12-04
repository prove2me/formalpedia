-- Prove2me | Theorems.hex_b9.hex_ec.Thm_GlobalTheory_AutMult_Model_multIn_char_eq_zero
-- name    : GlobalTheory.AutMult.Model.multIn_char_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:00:26.58759+00:00
-- url     : https://prove2.me/theorems/b9ecb2e7-3194-5a25-af3d-73e0640b47d0
-- title:
--   Model: mult In char eq zero
-- statement:
--   The Model construction uses the mult In char eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemL2AutomorphicCharacter.lean#L82-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemL2AutomorphicCharacter.lean#L82-L95

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.Mem.Th GlobalTheory.Cusp.Model GlobalTheory.CuspDecay.Model
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.AutMult GlobalTheory.AutMult.Model
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ] {μ : Measure G} [SFinite μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

theorem GlobalTheory.AutMult.Model.multIn_char_eq_zero [NeZero μ] {χ : G →* Circle} (hχ : Continuous χ) {γ : G} (hγ : γ ∈ Γ) (h : χ γ ≠ 1)
    (U : Submodule ℂ (L2 Γ μ)) : multIn (charRep χ) (R Γ μ) U = 0 := by sorry
