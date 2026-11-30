-- Prove2me | Theorems.hex_89.hex_5f.Thm_GlobalTheory_LKMid_mark_isRoot_pol
-- name    : GlobalTheory.LKMid.mark_isRoot_pol
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:11.361195+00:00
-- url     : https://prove2.me/theorems/895fa5ed-01fe-56ac-b8d2-04ae00d94614
-- title:
--   LKMid: mark is Root pol
-- statement:
--   The LKMid construction uses the mark is Root pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MarkedRootRealSignatureOne.lean#L18-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MarkedRootRealSignatureOne.lean#L18-L45

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_52.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedRootRealSignatureOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid

theorem GlobalTheory.LKMid.mark_isRoot_pol : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P : Pair G) (μ : ℂ), G.a = 1 → P.Mark μ →
    ∀ v : InfinitePlace G.F, sigPosH (G.gram_herm v) = 1 → P.pol.eval₂ v.embedding μ = 0 := by sorry
