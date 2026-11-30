-- Prove2me | Theorems.hex_d2.hex_65.Thm_GlobalTheory_Sieg_DlogOne_LD_pow
-- name    : GlobalTheory.Sieg.DlogOne.LD.pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:37:30.810428+00:00
-- url     : https://prove2.me/theorems/d265f8e0-63d3-4592-a1b0-ec0474bcdc86
-- title:
--   LD: pow
-- statement:
--   The LD construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DifferentiableAtGP.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DifferentiableAtGP.lean#L78-L84

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model Filter Topology
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.DlogOne

theorem GlobalTheory.Sieg.DlogOne.LD.pow {f : ℂ → ℂ} {L z : ℂ} (hf : LD f L z) (k : ℕ) : LD (fun w => f w ^ k) (k * L) z := by sorry
