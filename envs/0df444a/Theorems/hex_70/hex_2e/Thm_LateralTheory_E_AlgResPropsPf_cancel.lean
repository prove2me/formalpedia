-- Prove2me | Theorems.hex_70.hex_2e.Thm_LateralTheory_E_AlgResPropsPf_cancel
-- name    : LateralTheory.E.AlgResPropsPf.cancel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:39:33.640148+00:00
-- url     : https://prove2.me/theorems/702eddbd-0e15-52eb-9c57-07bf0ff03b20
-- title:
--   Alg Res Props Pf: cancel
-- statement:
--   The Alg Res Props Pf construction uses the cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AlgResPropsPf.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AlgResPropsPf.lean#L9-L14

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.AlgResPropsPf
open LateralTheory.E.t_E3Cut

theorem LateralTheory.E.AlgResPropsPf.cancel {A B C : CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ C) (h : AlgRes (f ≫ g)) : AlgRes g := by sorry
