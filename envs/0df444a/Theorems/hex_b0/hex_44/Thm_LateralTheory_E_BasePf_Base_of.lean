-- Prove2me | Theorems.hex_b0.hex_44.Thm_LateralTheory_E_BasePf_Base_of
-- name    : LateralTheory.E.BasePf.Base_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:40:07.65826+00:00
-- url     : https://prove2.me/theorems/b0443da1-58e3-5206-8aab-a7ecf65c5e11
-- title:
--   Base Pf: Base of
-- statement:
--   The Base Pf construction uses the Base of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BasePf.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BasePf.lean#L19-L38

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_bc.hex_f8.Def_Development_EtaleCohomology_EtaleSheaves_BasePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.BasePf

theorem LateralTheory.E.BasePf.Base_of (h : LateralTheory.E.t_E3Cut.EtaleBaseChangeFractionFieldIndEtaleOverPolynomial) : LateralTheory.E.t_E3Cut.Base := by sorry
