-- Prove2me | Theorems.hex_72.hex_1e.Thm_GlobalTheory_T_dual_family_is_basis
-- name    : GlobalTheory.T.dual_family_is_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:18:53.137778+00:00
-- url     : https://prove2.me/theorems/721e97fd-c1cb-4227-bec4-73061b24816c
-- title:
--   T: dual family is basis
-- statement:
--   The T construction uses the dual family is basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualFamilyIsBasisStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualFamilyIsBasisStatement.lean#L8-L9

import Mathlib
import Definitions.hex_58.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualFamilyIsBasis
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_70.hex_61.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualFamilyIsBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dual_family_is_basis : ∀ (V : Type) [CommRing V] (L : Type) [AddCommGroup L] [Module V L] (n : ℕ) (b : Module.Basis (Fin n) V L) (u : Fin n → L) (f : Fin n → (L →ₗ[V] V)) (N : V), IsUnit N → (∀ i j, f j (u i) = if i = j then N else 0) → LinearIndependent V u ∧ Submodule.span V (Set.range u) = ⊤ := by sorry
