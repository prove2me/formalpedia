-- Prove2me | Theorems.hex_88.hex_aa.Thm_GlobalTheory_T_exists_valuationSubring_extending_ringHom
-- name    : GlobalTheory.T.exists_valuationSubring_extending_ringHom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:54:25.70179+00:00
-- url     : https://prove2.me/theorems/88aac2db-395c-4517-a476-c3abf8667530
-- title:
--   T: exists valuation Subring extending ring Hom
-- statement:
--   The T construction uses the exists valuation Subring extending ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsValuationSubringExtendingRingHomStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsValuationSubringExtendingRingHomStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationSubringExtendingRingHom
import Mathlib
import Definitions.hex_cd.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationSubringExtendingRingHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_valuationSubring_extending_ringHom : ∀ (W Ω k : Type) [CommRing W] [Field Ω] [Field k] [IsAlgClosed k] (j : W →+* Ω), Function.Injective j → ∀ g : W →+* k, ∃ (U : ValuationSubring Ω) (hU : ∀ w, j w ∈ U) (h : U →+* k), ∀ w, h ⟨j w, hU w⟩ = g w := by sorry
