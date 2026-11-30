-- Prove2me | Theorems.hex_6f.hex_80.Thm_GlobalTheory_CMRam_exists_conj_lattice
-- name    : GlobalTheory.CMRam.exists_conj_lattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:18:23.297208+00:00
-- url     : https://prove2.me/theorems/6f80526a-fcf2-58f7-b7ec-540767382910
-- title:
--   CMRam: exists conj lattice
-- statement:
--   The CMRam construction uses the exists conj lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsConjLattice.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsConjLattice.lean#L17-L25

import Mathlib
import Definitions.hex_cc.hex_54.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_TorIsoId
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TendstoCoeffZero
import Definitions.hex_a5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.CMRam GlobalTheory.FieldSize
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CMRam
open WeierstrassCurve

theorem GlobalTheory.CMRam.exists_conj_lattice (σ : ℂ ≃+* ℂ) (L : PeriodPair) :
    ∃ L' : PeriodPair, L'.g₂ = σ L.g₂ ∧ L'.g₃ = σ L.g₃ := by sorry
