-- Prove2me | Theorems.hex_ae.hex_7a.Thm_LateralTheory_E_IECompPf_et_fp
-- name    : LateralTheory.E.IECompPf.et_fp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:39:31.999278+00:00
-- url     : https://prove2.me/theorems/ae7a855c-2852-5f88-94ad-ae1108a0b15a
-- title:
--   IEComp Pf: et fp
-- statement:
--   The IEComp Pf construction uses the et fp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IECompPf.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IECompPf.lean#L22-L23

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_f0.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_IECompPf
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
open LateralTheory LateralTheory.E LateralTheory.E.IECompPf
open LateralTheory.E.t_E3Cut

theorem LateralTheory.E.IECompPf.et_fp : Et ≤ MorphismProperty.isFinitelyPresentable.{0} CommRingCat.{0} := by sorry
