-- Prove2me | Theorems.hex_99.hex_c1.Thm_LateralTheory_E_CovPf_unit_of_hom
-- name    : LateralTheory.E.CovPf.unit_of_hom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:59.816271+00:00
-- url     : https://prove2.me/theorems/99c13bc0-6fa0-5e9b-a524-92cc46d618d5
-- title:
--   Cov Pf: unit of hom
-- statement:
--   The Cov Pf construction uses the unit of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AicschOfImm.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AicschOfImm.lean#L28-L31

import Definitions.hex_57.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_AICAcycPf
import Definitions.hex_89.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_AicschOfImm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.CovPf

theorem LateralTheory.E.CovPf.unit_of_hom {W Z : Scheme.{0}} (i : W ⟶ Z) (q : ℕ) (hq : IsUnit (q : Γ(Z, ⊤))) :
    IsUnit (q : Γ(W, ⊤)) := by sorry
