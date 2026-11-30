-- Prove2me | Theorems.hex_82.hex_b1.Thm_LateralTheory_E_SpecAICPf_aic_of_local
-- name    : LateralTheory.E.SpecAICPf.aic_of_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:29:33.776345+00:00
-- url     : https://prove2.me/theorems/82b120d4-be8d-58c3-a2a0-259b60285bba
-- title:
--   Spec AICPf: aic of local
-- statement:
--   The Spec AICPf construction uses the aic of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecAICPf.lean#L81-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecAICPf.lean#L81-L108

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

theorem LateralTheory.E.SpecAICPf.aic_of_local {R : Type} [CommRing R] [IsDomain R]
    (h : ∀ v : MaximalSpectrum R, AIC (Localization.AtPrime v.asIdeal)) : AIC R := by sorry
