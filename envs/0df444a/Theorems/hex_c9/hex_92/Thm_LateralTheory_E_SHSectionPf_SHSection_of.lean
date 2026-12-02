-- Prove2me | Theorems.hex_c9.hex_92.Thm_LateralTheory_E_SHSectionPf_SHSection_of
-- name    : LateralTheory.E.SHSectionPf.SHSection_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:58.808161+00:00
-- url     : https://prove2.me/theorems/c9927e06-a0cf-537a-b206-300510792389
-- title:
--   SHSection Pf: SHSection of
-- statement:
--   The SHSection Pf construction uses the SHSection of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHSectionPf.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHSectionPf.lean#L15-L21

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_d7.hex_9f.Def_Development_EtaleCohomology_EtaleSheaves_SHSectionPf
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
open LateralTheory LateralTheory.E LateralTheory.E.SHSectionPf

theorem LateralTheory.E.SHSectionPf.SHSection_of (h1 : SHAlgSec) (h2 : EtAffNbhd) : LateralTheory.E.t_E3Cut.SHSection := by sorry
