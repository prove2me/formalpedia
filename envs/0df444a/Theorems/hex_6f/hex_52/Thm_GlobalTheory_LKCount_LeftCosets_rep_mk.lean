-- Prove2me | Theorems.hex_6f.hex_52.Thm_GlobalTheory_LKCount_LeftCosets_rep_mk
-- name    : GlobalTheory.LKCount.LeftCosets.rep_mk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:29.077364+00:00
-- url     : https://prove2.me/theorems/6f52cdb7-afab-5145-a912-9901e19b064b
-- title:
--   Left Cosets: rep mk
-- statement:
--   The Left Cosets construction uses the rep mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabEqStabilizer.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabEqStabilizer.lean#L30-L33

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_11.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabEqStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKCount
open GlobalTheory.LKCount.LeftCosets
variable {Γ G : Type} [Group Γ] [Group G] (ι : Γ →* G) (K : Subgroup G)
variable {ι K}

theorem GlobalTheory.LKCount.LeftCosets.rep_mk (x : G) : ∃ k ∈ K, rep ι K (mk ι K x) = x * k := by sorry
