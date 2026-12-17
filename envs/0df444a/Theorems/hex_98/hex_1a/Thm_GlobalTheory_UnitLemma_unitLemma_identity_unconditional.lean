-- Prove2me | Theorems.hex_98.hex_1a.Thm_GlobalTheory_UnitLemma_unitLemma_identity_unconditional
-- name    : GlobalTheory.UnitLemma.unitLemma_identity_unconditional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:17:24.456468+00:00
-- url     : https://prove2.me/theorems/981afda3-8934-5be8-ae4b-336f07f06273
-- title:
--   Unit Lemma: unit Lemma identity unconditional
-- statement:
--   The Unit Lemma construction uses the unit Lemma identity unconditional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLemmaUnramifiedProductUnitaryGroups.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLemmaUnramifiedProductUnitaryGroups.lean#L10-L13

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_70.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLemmaUnitaryGroupEveryResidueOfLieStatement
import Definitions.hex_a6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaLieAlgebraUnitaryGroupOfJacquetRallisStatement
import Definitions.hex_af.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisUnitMatchAllRanksStatement
import Definitions.hex_79.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLemmaUnramifiedProductUnitaryGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
open GlobalTheory GlobalTheory.UnitLemma

theorem GlobalTheory.UnitLemma.unitLemma_identity_unconditional :
    ∀ (K : UQ) (B₁ B₂ : InvAlg K), B₁.g * B₁.σ B₁.g = 1 → B₂.g * B₂.σ B₂.g = 1 →
      (B₁.P * B₂.P).Separable → InvAlg.Identity B₁ B₂ := by sorry
