-- Prove2me | Theorems.hex_b2.hex_08.Thm_LateralTheory_E_SpecAICPf_aic_equiv
-- name    : LateralTheory.E.SpecAICPf.aic_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:28:23.585012+00:00
-- url     : https://prove2.me/theorems/b208c470-ccec-585d-b6c7-d588076ddcef
-- title:
--   Spec AICPf: aic equiv
-- statement:
--   The Spec AICPf construction uses the aic equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecAICPf.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecAICPf.lean#L8-L15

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

theorem LateralTheory.E.SpecAICPf.aic_equiv {A A' : Type} [CommRing A] [CommRing A'] (e : A ≃+* A') (h : AIC A) : AIC A' := by sorry
