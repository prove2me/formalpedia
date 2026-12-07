-- Prove2me | Theorems.hex_a1.hex_88.Thm_P2M_GlobalTheory_CompanionTheory_LFUDom_inn__0_integral_mul_fa65e16a0dc1
-- name    : P2M_GlobalTheory_CompanionTheory_LFUDom_inn__0_integral_mul_fa65e16a0dc1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:01.506757+00:00
-- url     : https://prove2.me/theorems/a1889d9e-d349-543c-bc7f-e6da18f4666e
-- title:
--   P2 M Global Theory Companion Theory LFUDom inn  0 integral mul fa65e16a0dc1: P2 M Global Theory Companion Theory LFUDom inn  0 integral mul fa65e16a0dc1
-- statement:
--   The P2 M Global Theory Companion Theory LFUDom inn  0 integral mul fa65e16a0dc1 construction uses the P2 M Global Theory Companion Theory LFUDom inn  0 integral mul fa65e16a0dc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalInnerProductLeftIntegral.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalInnerProductLeftIntegral.lean#L41-L47

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_73.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductLeftIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom

theorem P2M_GlobalTheory_CompanionTheory_LFUDom_inn__0_integral_mul_fa65e16a0dc1 : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle) (κ : GL (Fin 2) F), κ ∈ integralGL F 2 → ∀ (h : GL (Fin 2) F) (g : GL (Fin 3) F),
    Ad3.LFS.inn ψ (Ad3.LFS.Φ0 F) (κ * h) g = Ad3.LFS.inn ψ (Ad3.LFS.Φ0 F) h g := by sorry

alias «GlobalTheory».«CompanionTheory».«LFUDom».«inn_Φ0_integral_mul» := P2M_GlobalTheory_CompanionTheory_LFUDom_inn__0_integral_mul_fa65e16a0dc1
