-- Prove2me | Theorems.hex_53.hex_bd.Thm_LateralTheory_E_AugBijPf_twGen_res
-- name    : LateralTheory.E.AugBijPf.twGen_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:06:42.012244+00:00
-- url     : https://prove2.me/theorems/53bddc31-7dfd-5510-884e-56dad4a0d24b
-- title:
--   Aug Bij Pf: tw Gen res
-- statement:
--   The Aug Bij Pf construction uses the tw Gen res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L180-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L180-L188

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AugBijPf

theorem LateralTheory.E.AugBijPf.twGen_res {q : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) (ζ : Prim q Γ(U, ⊤)) :
    Sec.res g (twGen 0 ζ) = twGen 0 (ζ.map g.appTop.hom) := by sorry
