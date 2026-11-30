-- Prove2me | Theorems.hex_9b.hex_e9.Thm_LateralTheory_E_SpecAICPf_card_roots_of_aic
-- name    : LateralTheory.E.SpecAICPf.card_roots_of_aic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:35.097437+00:00
-- url     : https://prove2.me/theorems/9be98db7-1de1-4e93-9129-0c6fe725f54b
-- title:
--   Spec AICPf: card roots of aic
-- statement:
--   The Spec AICPf construction uses the card roots of aic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecAICPf.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecAICPf.lean#L17-L32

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

theorem LateralTheory.E.SpecAICPf.card_roots_of_aic {A : Type} [CommRing A] [IsDomain A] (h : AIC A) :
    ∀ (n : ℕ) (p : A[X]), p.Monic → p.natDegree = n → Multiset.card p.roots = n := by sorry
