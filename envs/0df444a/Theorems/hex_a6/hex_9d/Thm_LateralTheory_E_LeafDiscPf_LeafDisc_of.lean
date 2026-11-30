-- Prove2me | Theorems.hex_a6.hex_9d.Thm_LateralTheory_E_LeafDiscPf_LeafDisc_of
-- name    : LateralTheory.E.LeafDiscPf.LeafDisc_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:08:34.616139+00:00
-- url     : https://prove2.me/theorems/a69d8509-7440-57ca-ad9e-44a3732b3a83
-- title:
--   Leaf Disc Pf: Leaf Disc of
-- statement:
--   The Leaf Disc Pf construction uses the Leaf Disc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiscPf.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiscPf.lean#L73-L83

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_b8.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafDiscPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC HomologicalComplex CochainComplex.HomComplex
open LateralTheory.E.LeafDiscPf

theorem LateralTheory.E.LeafDiscPf.LeafDisc_of : LateralTheory.E.LeafLevelPf.LeafDisc := by sorry
