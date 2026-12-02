-- Prove2me | Theorems.hex_d2.hex_01.Thm_LateralTheory_E_LocEtPf_et_res
-- name    : LateralTheory.E.LocEtPf.et_res
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:39.773264+00:00
-- url     : https://prove2.me/theorems/d201d33d-ed43-57d2-a371-f9429c671f9f
-- title:
--   Loc Et Pf: et res
-- statement:
--   The Loc Et Pf construction uses the et res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocEtPf.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocEtPf.lean#L8-L13

import Definitions.hex_ec.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_GlobalPf
import Definitions.hex_ef.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_LocEtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.GlobalPf
open LateralTheory LateralTheory.E LateralTheory.E.LocEtPf

theorem LateralTheory.E.LocEtPf.et_res {X : Scheme.{0}} {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    Et (X.presheaf.map (homOfLE h).op) := by sorry
