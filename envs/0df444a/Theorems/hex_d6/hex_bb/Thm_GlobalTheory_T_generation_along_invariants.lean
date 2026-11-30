-- Prove2me | Theorems.hex_d6.hex_bb.Thm_GlobalTheory_T_generation_along_invariants
-- name    : GlobalTheory.T.generation_along_invariants
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:25:05.329083+00:00
-- url     : https://prove2.me/theorems/d6bb8c91-e30f-5103-a536-3ef8a186058c
-- title:
--   T: generation along invariants
-- statement:
--   The T construction uses the generation along invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GenerationAlongInvariantsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GenerationAlongInvariantsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_aa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GenerationAlongInvariants
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_6c.hex_96.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GenerationAlongInvariantsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.generation_along_invariants : ∀ (p : ℕ) (C : Type) [Field C] (R : Type) [CommRing R] [Algebra R C] (N N' : Type) [AddCommGroup N] [AddCommGroup N'] (M : Submodule R (N → C)) (M' : Submodule R (N' → C)) (j : N →+ N') (K : AddSubgroup N), M'.map (LinearMap.funLeft R C (j : N → N')) = invFun M K → GenAF p M' ⊥ → GenAF p M K := by sorry
