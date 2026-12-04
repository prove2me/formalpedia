-- Prove2me | Theorems.hex_80.hex_19.Thm_GlobalTheory_Katz_frMap_frobenius
-- name    : GlobalTheory.Katz.frMap_frobenius
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:08:42.707405+00:00
-- url     : https://prove2.me/theorems/80190a26-acc8-57ed-a19e-3a7186ee65f4
-- title:
--   Katz: fr Map frobenius
-- statement:
--   The Katz construction uses the fr Map frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstLiftXPowFrob.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstLiftXPowFrob.lean#L57-L63

import Mathlib
import Definitions.hex_a4.hex_54.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPull
import Definitions.hex_c0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstLiftXPowFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.Katz
variable (p : ℕ) [Fact p.Prime] {k k' k'' : Type} [Field k] [CharP k p] [Field k'] [CharP k' p]
  [Field k''] [CharP k'' p]

theorem GlobalTheory.Katz.frMap_frobenius [PerfectRing k p] : frMap p (frobenius k p) = KatzF.sig p k := by sorry
