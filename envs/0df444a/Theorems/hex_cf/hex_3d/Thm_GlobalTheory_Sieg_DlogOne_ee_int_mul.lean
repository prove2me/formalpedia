-- Prove2me | Theorems.hex_cf.hex_3d.Thm_GlobalTheory_Sieg_DlogOne_ee_int_mul
-- name    : GlobalTheory.Sieg.DlogOne.ee_int_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:03:52.625811+00:00
-- url     : https://prove2.me/theorems/cf3df19d-3c9d-4aa7-965b-5ec3f19bb33f
-- title:
--   Dlog One: ee int mul
-- statement:
--   The Dlog One construction uses the ee int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DifferentiableAtGP.lean#L139-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DifferentiableAtGP.lean#L139-L144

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
open scoped UpperHalfPlane MatrixGroups Manifold
open Filter Topology

theorem GlobalTheory.Sieg.DlogOne.ee_int_mul (n : ℤ) (z : ℂ) :
    _root_.GlobalTheory.Sieg.ee (n * z) = _root_.GlobalTheory.Sieg.ee z ^ n := by sorry
