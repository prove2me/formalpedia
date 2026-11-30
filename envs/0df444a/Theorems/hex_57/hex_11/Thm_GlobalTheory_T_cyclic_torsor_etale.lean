-- Prove2me | Theorems.hex_57.hex_11.Thm_GlobalTheory_T_cyclic_torsor_etale
-- name    : GlobalTheory.T.cyclic_torsor_etale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:47:06.433134+00:00
-- url     : https://prove2.me/theorems/57110a0e-3aff-5fb5-acbc-fd617ea4a2a3
-- title:
--   T: cyclic torsor etale
-- statement:
--   The T construction uses the cyclic torsor etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CyclicTorsorEtale.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CyclicTorsorEtale.lean#L7-L10

import Mathlib
import Definitions.hex_ba.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairSplitSum
import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_b5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CyclicTorsorEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cyclic_torsor_etale : ∀ (B D : Type) [CommRing B] [CommRing D] [Algebra B D] (q : ℕ)
    (act : Multiplicative (ZMod q) →* (D ≃ₐ[B] D)),
    GlobalTheory.KeyOriginCut.IsZTorsor B D q act → Algebra.Etale B D := by sorry
