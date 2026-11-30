-- Prove2me | Theorems.hex_7a.hex_3b.Thm_LateralTheory_E_LocFormPf_sec_smul
-- name    : LateralTheory.E.LocFormPf.sec_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:27.212451+00:00
-- url     : https://prove2.me/theorems/7a3b9157-848b-545d-8054-8c568ce4bf47
-- title:
--   Loc Form Pf: sec smul
-- statement:
--   The Loc Form Pf construction uses the sec smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocFormPf.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocFormPf.lean#L66-L68

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf

theorem LateralTheory.E.LocFormPf.sec_smul (q : ℕ) (i : ℤ) (V : Scheme.{0}) (c : ULift.{1} (ZMod q)) (x : (twF q i).obj Γ(V, ⊤)) :
    ofRings.sec (twF q i) V (c • x) = c • ofRings.sec (twF q i) V x := by sorry
