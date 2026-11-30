-- Prove2me | Theorems.hex_c5.hex_fb.Thm_LateralTheory_CohomologicalPurity_FreeCovPf_sec_zero
-- name    : LateralTheory.CohomologicalPurity.FreeCovPf.sec_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:15.960299+00:00
-- url     : https://prove2.me/theorems/c5fb1e11-3042-553b-8fb1-08e439a05e69
-- title:
--   Free Cov Pf: sec zero
-- statement:
--   The Free Cov Pf construction uses the sec zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCovPf.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCovPf.lean#L30-L39

import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ba.hex_ac.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCovPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.FreeCovPf
variable {X : Scheme.{0}} (U V : X.Opens)

theorem LateralTheory.CohomologicalPurity.FreeCovPf.sec_zero (R : Type) [CommRing R] (Zs : Shv R) (z : Zs.val.obj (op (U ⊔ V : X.Opens).toScheme))
    (h : ∀ b, Zs.val.map (incl U V b).op z = 0) : z = 0 := by sorry
