-- Prove2me | Theorems.hex_a6.hex_c3.Thm_GlobalTheory_KeyOriginCut_etale_of_isZTorsor
-- name    : GlobalTheory.KeyOriginCut.etale_of_isZTorsor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:45:05.666322+00:00
-- url     : https://prove2.me/theorems/a6c36c30-4bcb-5d85-84b7-2d2dc8dc450e
-- title:
--   Key Origin Cut: etale of is ZTorsor
-- statement:
--   The Key Origin Cut construction uses the etale of is ZTorsor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPairSplitSum.lean#L9-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPairSplitSum.lean#L9-L48

import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_ba.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairSplitSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.KeyOriginCut

theorem GlobalTheory.KeyOriginCut.etale_of_isZTorsor (B D : Type) [CommRing B] [CommRing D] [Algebra B D] (q : ℕ)
    (act : Multiplicative (ZMod q) →* (D ≃ₐ[B] D)) (h : IsZTorsor B D q act) :
    Algebra.Etale B D := by sorry
