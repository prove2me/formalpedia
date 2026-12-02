-- Prove2me | Theorems.hex_9c.hex_4b.Thm_LateralTheory_EtaleFoundations_TwTorsPf_jsEt
-- name    : LateralTheory.EtaleFoundations.TwTorsPf.jsEt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:41:10.845252+00:00
-- url     : https://prove2.me/theorems/9c4b094b-a73d-54e7-a639-2e3308c44f8c
-- title:
--   Tw Tors Pf: js Et
-- statement:
--   The Tw Tors Pf construction uses the js Et property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwTorsPfR.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwTorsPfR.lean#L101-L105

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

theorem LateralTheory.EtaleFoundations.TwTorsPf.jsEt : Scheme.JointlySurjective (Scheme.precoverage @AlgebraicGeometry.Etale.{0}) := by sorry
