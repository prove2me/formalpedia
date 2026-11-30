-- Prove2me | Theorems.hex_d3.hex_8a.Thm_GlobalTheory_ResidueRoot_norm_add_lt_one
-- name    : GlobalTheory.ResidueRoot.norm_add_lt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:13:05.330721+00:00
-- url     : https://prove2.me/theorems/d38a5310-06c4-4929-8e74-5df426455df6
-- title:
--   Residue Root: norm add lt one
-- statement:
--   The Residue Root construction uses the norm add lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMemWpNormSubLtOne.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMemWpNormSubLtOne.lean#L29-L30

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_53.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSubOneNormLtOne
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions
open GlobalTheory GlobalTheory.ResidueRoot
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem GlobalTheory.ResidueRoot.norm_add_lt_one {a b : ℂ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 := by sorry
