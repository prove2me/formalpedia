-- Prove2me | Theorems.hex_91.hex_6d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_classParam_sup_eq_top_08afed68fa77
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_classParam_sup_eq_top_08afed68fa77
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:49:12.939261+00:00
-- url     : https://prove2.me/theorems/916d5d72-680e-59ad-b09e-952e0ee2e480
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani exists class Param sup eq top 08afed68fa77: P2 M Global Theory Companion Theory Hypotheses  Shintani exists class Param sup eq top 08afed68fa77
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani exists class Param sup eq top 08afed68fa77 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani exists class Param sup eq top 08afed68fa77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RayClassParametrizationExists.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RayClassParametrizationExists.lean#L16-L28

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_b5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsShintaniConeDomain
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
import Definitions.hex_c4.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayClassParametrizationExists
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_classParam_sup_eq_top_08afed68fa77 : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔣 : Ideal (𝓞 F)), 𝔣 ≠ ⊥ →
    ∀ 𝔞 : Ideal (𝓞 F), CoprimeTo F 𝔣 𝔞 →
      ∃ (𝔟 : Ideal (𝓞 F)) (J : Type) (_ : Fintype J) (r' : J → ℕ) (y : J → 𝓞 F) (v' : ∀ j, Fin (r' j) → 𝓞 F),
        ClassParam 𝔣 𝔞 𝔟 r' y v' ∧ 𝔟 ⊔ 𝔣 = ⊤ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«exists_classParam_sup_eq_top» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_classParam_sup_eq_top_08afed68fa77
