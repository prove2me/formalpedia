-- Prove2me | Theorems.hex_7e.hex_b5.Thm_LateralTheory_E_LocSlicePf_LocSlice_of
-- name    : LateralTheory.E.LocSlicePf.LocSlice_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:41:51.496947+00:00
-- url     : https://prove2.me/theorems/7eb5ecdb-35f6-4426-81c1-2e6656aa3b6b
-- title:
--   Loc Slice Pf: Loc Slice of
-- statement:
--   The Loc Slice Pf construction uses the Loc Slice of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalSlices.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalSlices.lean#L90-L96

import Definitions.hex_5b.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocPf
import Definitions.hex_2a.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 HomologicalComplex
open LateralTheory LateralTheory.E LateralTheory.E.LocSlicePf
variable (R : Type) [CommRing R] (X : Scheme.{0})

theorem LateralTheory.E.LocSlicePf.LocSlice_of (hI : InjOver) : LateralTheory.E.LeafLocPf.LocSlice := by sorry
