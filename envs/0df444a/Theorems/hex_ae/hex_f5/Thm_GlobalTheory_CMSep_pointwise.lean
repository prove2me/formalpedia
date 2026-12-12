-- Prove2me | Theorems.hex_ae.hex_f5.Thm_GlobalTheory_CMSep_pointwise
-- name    : GlobalTheory.CMSep.pointwise
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:06:18.013196+00:00
-- url     : https://prove2.me/theorems/aef51f90-4e13-555d-9f50-6d823f91f0fc
-- title:
--   CMSep: pointwise
-- statement:
--   The CMSep construction uses the pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeSeparatesEmbeddings.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeSeparatesEmbeddings.lean#L9-L22

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_81.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSeparatesEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.CMSep
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CMSep.pointwise {f g : E →+* ℂ} (h : ∀ x : FR E, f (x : E) = g (x : E)) (x : E) :
    g x = f x ∨ g x = starRingEnd ℂ (f x) := by sorry
