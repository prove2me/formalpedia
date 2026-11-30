-- Prove2me | Theorems.hex_ba.hex_ac.Thm_LateralTheory_EtaleFoundations_columnPf_kill_of
-- name    : LateralTheory.EtaleFoundations.columnPf.kill_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:30:14.321358+00:00
-- url     : https://prove2.me/theorems/baaccacf-b7aa-4f85-8f65-bd9d41d8310b
-- title:
--   column Pf: kill of
-- statement:
--   The column Pf construction uses the kill of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/columnPf.lean#L103-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/columnPf.lean#L103-L122

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_fd.hex_f8.Def_Development_EtaleCohomology_TateTwists_columnPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory.EtaleFoundations.columnPf

theorem LateralTheory.EtaleFoundations.columnPf.kill_of : kill := by sorry
