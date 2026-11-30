-- Prove2me | Theorems.hex_c6.hex_0a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_finite_totPos_units_bounded_ratio_2d501bfae66c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_finite_totPos_units_bounded_ratio_2d501bfae66c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:09:10.698288+00:00
-- url     : https://prove2.me/theorems/c60ab366-3bdc-5579-a0bc-faac4be34df8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani finite tot Pos units bounded ratio 2d501bfae66c: P2 M Global Theory Companion Theory Hypotheses  Shintani finite tot Pos units bounded ratio 2d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani finite tot Pos units bounded ratio 2d501bfae66c construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani finite tot Pos units bounded ratio 2d501bfae66c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteUnitsBoundedEmbeddingRatio.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteUnitsBoundedEmbeddingRatio.lean#L36-L48

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_23.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifference
import Definitions.hex_29.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteUnitsBoundedEmbeddingRatio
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
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_finite_totPos_units_bounded_ratio_2d501bfae66c : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (R : ℝ),
    {u : (𝓞 F)ˣ | TotPos F ((u : 𝓞 F) : F) ∧ ∀ σ τ : F →+* ℝ, σ ((u : 𝓞 F) : F) ≤ R * τ ((u : 𝓞 F) : F)}.Finite := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«finite_totPos_units_bounded_ratio» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_finite_totPos_units_bounded_ratio_2d501bfae66c
