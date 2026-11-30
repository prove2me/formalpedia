-- Prove2me | Theorems.hex_78.hex_62.Thm_LateralTheory_E_SpecAICPf_SpecAIC_of
-- name    : LateralTheory.E.SpecAICPf.SpecAIC_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:31.0252+00:00
-- url     : https://prove2.me/theorems/7862ca98-0fcf-53bb-8f0e-8206e887965f
-- title:
--   Spec AICPf: Spec AIC of
-- statement:
--   The Spec AICPf construction uses the Spec AIC of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecAICPf.lean#L122-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecAICPf.lean#L122-L137

import Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
import Definitions.hex_32.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_SpecAICPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SpecAICPf
open CategoryTheory AlgebraicGeometry

theorem LateralTheory.E.SpecAICPf.SpecAIC_of : LateralTheory.E.FibreEqvPf.SpecAIC := by sorry
