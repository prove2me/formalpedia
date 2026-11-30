-- Prove2me | Theorems.hex_d6.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeKernel_main
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LocFreeKernel.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:21:23.307955+00:00
-- url     : https://prove2.me/theorems/d68b283b-9ae4-5cb4-bd8b-1eca5cb750f2
-- title:
--   Loc Free Kernel: main
-- statement:
--   The Loc Free Kernel construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocallyFreeOfShortExact.lean#L65-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocallyFreeOfShortExact.lean#L65-L122

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_77.hex_64.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChangeStatement
import Definitions.hex_6d.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjectiveStatement
import Definitions.hex_88.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfShortExact
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LocFreeKernel

theorem GlobalTheory.CompanionTheory.Ar.Num.LocFreeKernel.main : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {E E₁ E₂ : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E₁] [Module Ω E₁] [AddCommGroup E₂] [Module Ω E₂] (i : E₁ →ₗ[Ω] E) (q : E →ₗ[Ω] E₂), Function.Injective i → Function.Surjective q → LinearMap.range i = LinearMap.ker q → ∀ (L : AddSubgroup E) (r₁ r₂ : ℕ), LocFree R (r₁ + r₂) L → LocFree R r₂ (L.map q.toAddMonoidHom) → LocFree R r₁ (L.comap i.toAddMonoidHom) := by sorry
