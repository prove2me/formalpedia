-- Prove2me | Theorems.hex_b2.hex_b8.Thm_GlobalTheory_SiegTwo_sg_jets
-- name    : GlobalTheory.SiegTwo.sg_jets
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:56:54.08103+00:00
-- url     : https://prove2.me/theorems/b2b83db8-6244-5b90-9a85-19f87442995c
-- title:
--   Sieg Two: sg jets
-- statement:
--   The Sieg Two construction uses the sg jets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsupp.lean#L443-L510
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsupp.lean#L443-L510

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model Filter
open GlobalTheory GlobalTheory.SiegTwo
variable {M : ℕ} {A : ℤ} {v : ℂ}

theorem GlobalTheory.SiegTwo.sg_jets {c : ℕ} {b : ℤ} (hM : 0 < M) (hadm : admitted c ![(A : ℚ) / M, (b : ℚ) / M]) (h1 : ¬ (M : ℤ) ∣ A)
    (h2 : ¬ (M : ℤ) ∣ A * c) :
    ∃ (k : ℤ) (a g : ℕ → ℂ),
      HasQ M (fun τ => sg c ![(A : ℚ) / M, (b : ℚ) / M] τ * ee (-((k : ℂ) / M) * (τ : ℂ))) a ∧
      HasQ M (fun τ => -cF c 1 ![(A : ℚ) / M, (b : ℚ) / M] τ *
        (sg c ![(A : ℚ) / M, (b : ℚ) / M] τ * ee (-((k : ℂ) / M) * (τ : ℂ)))) g ∧
      (∀ n : ℕ, (a n, g n) ∈ jets M A (ee ((b : ℂ) / M)) (k + n)) ∧
      ∃ i : ℤ, a 0 = ee ((b : ℂ) / M) ^ i ∨ a 0 = -ee ((b : ℂ) / M) ^ i := by sorry
