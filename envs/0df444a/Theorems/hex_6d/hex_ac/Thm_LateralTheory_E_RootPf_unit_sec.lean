-- Prove2me | Theorems.hex_6d.hex_ac.Thm_LateralTheory_E_RootPf_unit_sec
-- name    : LateralTheory.E.RootPf.unit_sec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:58:55.524211+00:00
-- url     : https://prove2.me/theorems/6dace4d6-0a6c-5c29-b39e-ab6849f7d30f
-- title:
--   Root Pf: unit sec
-- statement:
--   The Root Pf construction uses the unit sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RootPf.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RootPf.lean#L8-L13

import Definitions.hex_71.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_ChartSurjCut
import Definitions.hex_5b.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_RootPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.RootPf

theorem LateralTheory.E.RootPf.unit_sec {Z : Scheme.{0}} (q : ℕ) (A : Type) [CommRing A] (p : Z ⟶ Spec (CommRingCat.of A))
    (hq : IsUnit (q : A)) (U : Z.Opens) : IsUnit (q : Γ(Z, U)) := by sorry
