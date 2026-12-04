-- Prove2me | Theorems.hex_bc.hex_b1.Thm_GlobalTheory_RatGen_rational_points_generate
-- name    : GlobalTheory.RatGen.rational_points_generate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:48:38.390611+00:00
-- url     : https://prove2.me/theorems/bcb105d3-90d5-50b0-9f30-56329da93e06
-- title:
--   Rat Gen: rational points generate
-- statement:
--   The Rat Gen construction uses the rational points generate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalPointsGenerate.lean#L204-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalPointsGenerate.lean#L204-L262

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_1b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsGenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatGen
open scoped TensorProduct Matrix ComplexOrder
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.RatGen.rational_points_generate : ∀ (D : D7) (V : HSp D) (c : CoefA V), V.IsPosDef → V.SigOK → c.Is → Subgroup.closure {γ : GQ V | LinearMap.trace ℂ c.W (c.ρ γ) ≠ 0} = ⊤ ∧ (∀ U : Submodule ℂ c.W, (∀ γ : GQ V, U.map (c.ρ γ) ≤ U) → U = ⊥ ∨ U = ⊤) ∧ ∀ u ∈ GinfC V, ∀ N ∈ nhds u, ∃ γ ∈ GQ V, ∃ k ∈ GfC V, γ * k ∈ N ∧ γ * k ∈ GinfC V := by sorry
