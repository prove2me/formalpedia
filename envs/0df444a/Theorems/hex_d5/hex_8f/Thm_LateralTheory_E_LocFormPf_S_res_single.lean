-- Prove2me | Theorems.hex_d5.hex_8f.Thm_LateralTheory_E_LocFormPf_S_res_single
-- name    : LateralTheory.E.LocFormPf.S_res_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:50:42.48948+00:00
-- url     : https://prove2.me/theorems/d58fb820-e591-5871-b2d3-a99d2630f745
-- title:
--   Loc Form Pf: S res single
-- statement:
--   The Loc Form Pf construction uses the S res single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocFormPf.lean#L93-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocFormPf.lean#L93-L100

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

theorem LateralTheory.E.LocFormPf.S_res_single (q : ℕ) (i : ℤ) {W V : Scheme.{0}} (k : W ⟶ V) (ξ : Prim q Γ(V, ⊤)) (a : ULift.{1} (ZMod q)) :
    Sec.res k (S q i V (Finsupp.single ξ a)) = S q i W (Finsupp.single (ξ.map k.appTop.hom) a) := by sorry
