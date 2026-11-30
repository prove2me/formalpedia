-- Prove2me | Theorems.hex_7c.hex_f5.Thm_GlobalTheory_T_etale_prod_of_etale
-- name    : GlobalTheory.T.etale_prod_of_etale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:18:15.834164+00:00
-- url     : https://prove2.me/theorems/7cf569f6-5f39-48de-a43a-4b09f6da305f
-- title:
--   T: etale prod of etale
-- statement:
--   The T construction uses the etale prod of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleProdOfEtaleStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleProdOfEtaleStatement.lean#L5-L6

import Mathlib
import Definitions.hex_6e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleProdOfEtale
import Mathlib
import Definitions.hex_85.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleProdOfEtaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etale_prod_of_etale : ∀ (B A₁ A₂ : Type) [CommRing B] [CommRing A₁] [CommRing A₂] [Algebra B A₁] [Algebra B A₂], Algebra.Etale B A₁ → Algebra.Etale B A₂ → Algebra.Etale B (A₁ × A₂) := by sorry
