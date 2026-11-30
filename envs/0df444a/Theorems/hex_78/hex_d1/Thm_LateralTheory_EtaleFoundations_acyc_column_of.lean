-- Prove2me | Theorems.hex_78.hex_d1.Thm_LateralTheory_EtaleFoundations_acyc_column_of
-- name    : LateralTheory.EtaleFoundations.acyc.column_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:56:53.618272+00:00
-- url     : https://prove2.me/theorems/78d12ede-77b9-58a1-bc6b-bc316d2590ee
-- title:
--   acyc: column of
-- statement:
--   The acyc construction uses the column of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ColumnOf.lean#L100-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ColumnOf.lean#L100-L100

import Definitions.hex_0f.hex_bd.Def_Development_EtaleCohomology_TateTwists_MapMapEq
import Definitions.hex_1d.hex_6f.Def_Development_EtaleCohomology_TateTwists_ColumnOf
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

theorem LateralTheory.EtaleFoundations.acyc.column_of : LateralTheory.EtaleFoundations.acyc.column := by sorry
