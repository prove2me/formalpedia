-- Prove2me | Theorems.hex_6e.hex_1a.Thm_LateralTheory_E_SHTensorPf_SHTensor_of
-- name    : LateralTheory.E.SHTensorPf.SHTensor_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:39:53.751165+00:00
-- url     : https://prove2.me/theorems/6e1ad548-723a-5b5b-bbd0-9302364e279d
-- title:
--   SHTensor Pf: SHTensor of
-- statement:
--   The SHTensor Pf construction uses the SHTensor of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHTensorPf.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHTensorPf.lean#L27-L33

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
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
open LateralTheory LateralTheory.E LateralTheory.E.SHTensorPf

theorem LateralTheory.E.SHTensorPf.SHTensor_of (hH : LateralTheory.E.t_E3Cut.HensInt) (hL : LocTensor) (hS : SepTensor) : LateralTheory.E.t_E3Cut.SHTensor := by sorry
