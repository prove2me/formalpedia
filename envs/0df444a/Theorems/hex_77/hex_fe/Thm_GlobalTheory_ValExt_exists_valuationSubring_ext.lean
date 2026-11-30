-- Prove2me | Theorems.hex_77.hex_fe.Thm_GlobalTheory_ValExt_exists_valuationSubring_ext
-- name    : GlobalTheory.ValExt.exists_valuationSubring_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:24:28.781001+00:00
-- url     : https://prove2.me/theorems/77fe0a03-05eb-4db1-ab8d-a79e116a94b3
-- title:
--   Val Ext: exists valuation Subring ext
-- statement:
--   The Val Ext construction uses the exists valuation Subring ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsValuationSubringExtendingRingHom.lean#L154-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsValuationSubringExtendingRingHom.lean#L154-L231

import Mathlib
import Definitions.hex_e2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationSubringExtendingRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ValExt

theorem GlobalTheory.ValExt.exists_valuationSubring_ext : ∀ (W Ω k : Type) [CommRing W] [Field Ω] [Field k] [IsAlgClosed k]
    (j : W →+* Ω), Function.Injective j → ∀ g : W →+* k, ∃ (U : ValuationSubring Ω) (hU : ∀ w, j w ∈ U)
      (h : U →+* k), ∀ w, h ⟨j w, hU w⟩ = g w := by sorry
