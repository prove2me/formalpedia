-- Prove2me | Theorems.hex_82.hex_39.Thm_LateralTheory_E_TruncPf_pull_id
-- name    : LateralTheory.E.TruncPf.pull_id
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:55:56.584265+00:00
-- url     : https://prove2.me/theorems/82396c12-c64c-5868-9e75-4c6f5df046d0
-- title:
--   Trunc Pf: pull id
-- statement:
--   The Trunc Pf construction uses the pull id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncPf.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncPf.lean#L31-L35

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncPf
variable (R : Type) [CommRing R] (F : Shv R)

theorem LateralTheory.E.TruncPf.pull_id {K : Cx R} (m : ℤ) (x : HK R K F m) : HK.pull R (𝟙 K) F m x = x := by sorry
