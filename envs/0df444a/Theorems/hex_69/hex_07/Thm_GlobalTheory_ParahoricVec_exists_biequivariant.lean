-- Prove2me | Theorems.hex_69.hex_07.Thm_GlobalTheory_ParahoricVec_exists_biequivariant
-- name    : GlobalTheory.ParahoricVec.exists_biequivariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:02:03.942613+00:00
-- url     : https://prove2.me/theorems/6907b9aa-8273-4fd6-b56d-d41bbf50a845
-- title:
--   Parahoric Vec: exists biequivariant
-- statement:
--   The Parahoric Vec construction uses the exists biequivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsBiequivariant.lean#L11-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsBiequivariant.lean#L11-L53

import Mathlib
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsParahoricVec
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.StepData ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ParahoricVec

theorem GlobalTheory.ParahoricVec.exists_biequivariant {G : Type} [Group G] (P J : Subgroup G) (c : P →* ℂˣ) (d : J →* ℂˣ)
    (h : ∀ (p : P) (j : J), (p : G) = j → c p = d j) :
    ∃ f : G → ℂ, f 1 = 1 ∧ (∀ (p : P) (x : G), f (p * x) = (c p : ℂ) * f x) ∧
      ∀ (x : G) (j : J), f (x * j) = f x * (d j : ℂ) := by sorry
