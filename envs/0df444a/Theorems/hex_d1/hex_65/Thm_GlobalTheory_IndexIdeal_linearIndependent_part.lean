-- Prove2me | Theorems.hex_d1.hex_65.Thm_GlobalTheory_IndexIdeal_linearIndependent_part
-- name    : GlobalTheory.IndexIdeal.linearIndependent_part
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:52:58.608284+00:00
-- url     : https://prove2.me/theorems/d1655d2c-a32a-5f2c-8417-071c25f182a7
-- title:
--   Index Ideal: linear Independent part
-- statement:
--   The Index Ideal construction uses the linear Independent part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisLatTQuotPure.lean#L130-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisLatTQuotPure.lean#L130-L147

import Mathlib
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGramRelationsBlocksOrthogonal
import Definitions.hex_b5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociatesStatement
import Definitions.hex_47.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecompositionStatement
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialLatticeEndomorphismLiftStatement
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.IndexIdeal
variable {A R Λ O C : Type} [CommRing A] [CommRing R] [CommRing Λ] [CommRing O] [Field C] [Algebra A R] [Algebra A O]
  [Algebra A C] [Algebra O C] [IsScalarTower A O C] {ι : Λ →+* R} (hι : Submodule.span A (Set.range ι) = ⊤)
  {J : Type} [DecidableEq J] {σ : J → Λ →+* O} (hs : IsSplitting (embC C σ)) (k : J) (χ : R →ₐ[A] O)
  (hχ : ∀ a, χ (ι a) = σ k a) {T : Type} [AddCommGroup T] [Module A T] (ρ : Λ →+* Module.End A T)
  {κ : Type} [Fintype κ] [DecidableEq κ] (f : (κ → R) ≃ₗ[A] T) (hf : ∀ a r, f (ι a • r) = ρ a (f r))
include hχ hf

theorem GlobalTheory.IndexIdeal.linearIndependent_part : LinearIndependent C (part hs k ρ f) := by sorry
