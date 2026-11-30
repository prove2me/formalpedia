-- Prove2me | Theorems.hex_54.hex_dc.Thm_GlobalTheory_AwayOrb_eventually_compL_mem_intPts
-- name    : GlobalTheory.AwayOrb.eventually_compL_mem_intPts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:35.454031+00:00
-- url     : https://prove2.me/theorems/54dcfdbb-468c-539e-82cf-fb05788d7670
-- title:
--   Away Orb: eventually comp L mem int Pts
-- statement:
--   The Away Orb construction uses the eventually comp L mem int Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHodgeLatticeGermSystem.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHodgeLatticeGermSystem.lean#L110-L112

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHodgeLatticeGermSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb
open scoped TensorProduct Classical
noncomputable section

theorem GlobalTheory.AwayOrb.eventually_compL_mem_intPts : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (Ω : Set G.GAf),
    IsCompact Ω → ∀ᶠ w in Filter.cofinite, ∀ h ∈ Ω, compL G w h ∈ intPts G w := by sorry
