-- Prove2me | Theorems.hex_7d.hex_3f.Thm_P2M_GlobalTheory_VertUnitsNoeth_mem_originIdeal_iff__5eea7b589d8b
-- name    : P2M_GlobalTheory_VertUnitsNoeth_mem_originIdeal_iff__5eea7b589d8b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:45:25.351382+00:00
-- url     : https://prove2.me/theorems/7d3f021a-b3a2-5981-92e5-eee455ccd36a
-- title:
--   P2 M Global Theory Vert Units Noeth mem origin Ideal iff  5eea7b589d8b: P2 M Global Theory Vert Units Noeth mem origin Ideal iff  5eea7b589d8b
-- statement:
--   The P2 M Global Theory Vert Units Noeth mem origin Ideal iff  5eea7b589d8b construction uses the P2 M Global Theory Vert Units Noeth mem origin Ideal iff  5eea7b589d8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianModelOfDivisorOfConstants.lean#L121-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianModelOfDivisorOfConstants.lean#L121-L142

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
import Definitions.hex_80.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianModelOfDivisorOfConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.VertUnitsNoeth
open GlobalTheory.NormalApprox

theorem P2M_GlobalTheory_VertUnitsNoeth_mem_originIdeal_iff__5eea7b589d8b {T : Type} [CommRing T] [IsLocalRing T] (f : Polynomial T) :
    f ∈ GlobalTheory.KeyOriginCut.originIdeal T ↔ f.coeff 0 ∈ maximalIdeal T := by sorry

alias «GlobalTheory».«VertUnitsNoeth».«mem_originIdeal_iff'» := P2M_GlobalTheory_VertUnitsNoeth_mem_originIdeal_iff__5eea7b589d8b
