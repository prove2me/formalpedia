-- Prove2me | Theorems.hex_53.hex_92.Thm_GlobalTheory_K5_LevelDown_locallyConstantModPrimePow_of_le
-- name    : GlobalTheory.K5.LevelDown.locallyConstantModPrimePow_of_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:34:34.381127+00:00
-- url     : https://prove2.me/theorems/5392faad-331b-5a8b-a412-95b9c8bd0280
-- title:
--   Level Down: locally Constant Mod Prime Pow of le
-- statement:
--   The Level Down construction uses the locally Constant Mod Prime Pow of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupKummerDlogModPrimePowLevelL.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupKummerDlogModPrimePowLevelL.lean#L82-L85

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HodgeTateCupKummerClassesEqDlogDeterminantStatement
import Definitions.hex_14.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupKummerDlogModPrimePowLevelL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.LevelDown
open Polynomial GlobalTheory.K5 GlobalTheory.K5.Basic
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.LevelDown.locallyConstantModPrimePow_of_le {k m : ℕ} (h : k ≤ m) {w : Gal p Ω → Ω} (hw : LocallyConstantOneCochain m w) : LocallyConstantOneCochain k w := by sorry
