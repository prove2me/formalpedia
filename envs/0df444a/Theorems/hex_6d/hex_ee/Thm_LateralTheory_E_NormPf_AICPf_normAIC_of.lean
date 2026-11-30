-- Prove2me | Theorems.hex_6d.hex_ee.Thm_LateralTheory_E_NormPf_AICPf_normAIC_of
-- name    : LateralTheory.E.NormPf.AICPf.normAIC_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:02:48.889389+00:00
-- url     : https://prove2.me/theorems/6dee1821-7812-585f-8bd9-260fb6412cfe
-- title:
--   AICPf: norm AIC of
-- statement:
--   The AICPf construction uses the norm AIC of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/NormAICOf.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/NormAICOf.lean#L16-L24

import Definitions.hex_6a.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_OpenPf
import Definitions.hex_36.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_AlgClosedOfAic
import Definitions.hex_97.hex_ce.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_NormAICOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.NormPf LateralTheory.E.NormPf.AICPf

theorem LateralTheory.E.NormPf.AICPf.normAIC_of (ha : AffAIC) (hl : LocAIC) : NormAIC := by sorry
