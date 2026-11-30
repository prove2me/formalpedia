-- Prove2me | Theorems.hex_50.hex_ca.Thm_GlobalTheory_LKCount_LeftCosets_smul_mk
-- name    : GlobalTheory.LKCount.LeftCosets.smul_mk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:44:29.171218+00:00
-- url     : https://prove2.me/theorems/50ca71c1-deae-5f3d-9b02-8a3cd2179016
-- title:
--   Left Cosets: smul mk
-- statement:
--   The Left Cosets construction uses the smul mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabEqStabilizer.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabEqStabilizer.lean#L28-L28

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

theorem GlobalTheory.LKCount.LeftCosets.smul_mk (η : Γ) (x : G) : η • mk ι K x = mk ι K (ι η * x) := by sorry
