-- Prove2me | Theorems.hex_b4.hex_f6.Thm_LateralTheory_E_AugBijPf_unit_res
-- name    : LateralTheory.E.AugBijPf.unit_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:06:43.088171+00:00
-- url     : https://prove2.me/theorems/b4f6fb59-7b25-50fe-8e9e-82c3dd3b88bb
-- title:
--   Aug Bij Pf: unit res
-- statement:
--   The Aug Bij Pf construction uses the unit res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L31-L32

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

theorem LateralTheory.E.AugBijPf.unit_res {q : ℕ} {V T : Scheme.{0}} (g : V ⟶ T) (h : IsUnit (q : Γ(T, ⊤))) : IsUnit (q : Γ(V, ⊤)) := by sorry
