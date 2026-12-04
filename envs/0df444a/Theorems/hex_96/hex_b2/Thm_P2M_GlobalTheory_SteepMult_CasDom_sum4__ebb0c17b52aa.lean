-- Prove2me | Theorems.hex_96.hex_b2.Thm_P2M_GlobalTheory_SteepMult_CasDom_sum4__ebb0c17b52aa
-- name    : P2M_GlobalTheory_SteepMult_CasDom_sum4__ebb0c17b52aa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:56:09.897254+00:00
-- url     : https://prove2.me/theorems/96b2300a-caf7-578f-9243-28ac04fb98fe
-- title:
--   P2 M Global Theory Steep Mult Cas Dom sum4  ebb0c17b52aa: P2 M Global Theory Steep Mult Cas Dom sum4  ebb0c17b52aa
-- statement:
--   The P2 M Global Theory Steep Mult Cas Dom sum4  ebb0c17b52aa construction uses the P2 M Global Theory Steep Mult Cas Dom sum4  ebb0c17b52aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirSectionSumIdentity.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirSectionSumIdentity.lean#L38-L43

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTAct
import Definitions.hex_4e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonalityStatement
import Definitions.hex_27.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirSectionSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.CasDom
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

theorem P2M_GlobalTheory_SteepMult_CasDom_sum4__ebb0c17b52aa {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) :
    ∑ i, ∑ g, ∑ a, ∑ b, f i g a b = ∑ a, ∑ b, ∑ i, ∑ g, f i g a b := by sorry

alias «GlobalTheory».«SteepMult».«CasDom».«sum4'» := P2M_GlobalTheory_SteepMult_CasDom_sum4__ebb0c17b52aa
