-- Prove2me | Theorems.hex_4a.hex_3a.Thm_GlobalTheory_FinTrace_dcToOrbit_mk
-- name    : GlobalTheory.FinTrace.dcToOrbit_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:03.039556+00:00
-- url     : https://prove2.me/theorems/4a3a708e-cced-5bf1-9356-88deb0029507
-- title:
--   Fin Trace: dc To Orbit mk
-- statement:
--   The Fin Trace construction uses the dc To Orbit mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantsMonomialApproximation.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantsMonomialApproximation.lean#L20-L21

import Mathlib
import Definitions.hex_5b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEquivLocPart
import Definitions.hex_66.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantsMonomialApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.FinTrace

theorem GlobalTheory.FinTrace.dcToOrbit_mk (G : Type) [Group G] (H K : Subgroup G) (g : G) :
    dcToOrbit G H K (Quotient.mk _ g) = Quotient.mk _ (QuotientGroup.mk g : G ⧸ K) := by sorry
