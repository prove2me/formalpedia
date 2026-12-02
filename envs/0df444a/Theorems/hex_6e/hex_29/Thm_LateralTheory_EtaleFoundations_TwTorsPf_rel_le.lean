-- Prove2me | Theorems.hex_6e.hex_29.Thm_LateralTheory_EtaleFoundations_TwTorsPf_rel_le
-- name    : LateralTheory.EtaleFoundations.TwTorsPf.rel_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:41:14.627646+00:00
-- url     : https://prove2.me/theorems/6e293f8f-99c9-5e15-9563-a0d39b22d62e
-- title:
--   Tw Tors Pf: rel le
-- statement:
--   The Tw Tors Pf construction uses the rel le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwTorsPfR.lean#L66-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwTorsPfR.lean#L66-L72

import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
import Definitions.hex_c2.hex_0c.Def_Development_EtaleCohomology_TateTwists_TwTorsPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwTorsPf
variable {q : ℕ} [NeZero q] {k : Type} [Field k]

theorem LateralTheory.EtaleFoundations.TwTorsPf.rel_le (i : ℤ) (ζ0 : Prim q k) : twRel q i k ≤ LinearMap.ker (fn i ζ0) := by sorry
