-- Prove2me | Theorems.hex_ca.hex_67.Thm_GlobalTheory_Published_PoitouTate_Model_card_H2_gaussian_field
-- name    : GlobalTheory.Published.PoitouTate.Model.card_H2_gaussian_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:31.147921+00:00
-- url     : https://prove2.me/theorems/ca67d27b-c905-41dd-8ba0-959d51eb9458
-- title:
--   Model: card H2 gaussian field
-- statement:
--   The Model construction uses the card H2 gaussian field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/CardH2GaussianField.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/CardH2GaussianField.lean#L41-L46

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoitouTate GlobalTheory.Published.PoitouTate.Model

theorem GlobalTheory.Published.PoitouTate.Model.card_H2_gaussian_field (h : PoitouTateTotallyComplex) (v : HeightOneSpectrum (𝓞 Qi)) :
    Nat.card (H2 (muLoc Qi 2 2 (placeOf (AlgebraicClosure Qi) v))) = 4 := by sorry
