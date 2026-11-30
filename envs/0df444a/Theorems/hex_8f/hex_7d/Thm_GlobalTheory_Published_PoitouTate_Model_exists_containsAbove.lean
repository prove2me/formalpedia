-- Prove2me | Theorems.hex_8f.hex_7d.Thm_GlobalTheory_Published_PoitouTate_Model_exists_containsAbove
-- name    : GlobalTheory.Published.PoitouTate.Model.exists_containsAbove
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:55:53.256715+00:00
-- url     : https://prove2.me/theorems/8f7de72e-0856-5e72-9666-f1ea35951ef0
-- title:
--   Model: exists contains Above
-- statement:
--   The Model construction uses the exists contains Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/CardH2GaussianField.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/CardH2GaussianField.lean#L10-L17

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

theorem GlobalTheory.Published.PoitouTate.Model.exists_containsAbove (F : Type) [Field F] [NumberField F] (l : ℕ) [hl : Fact l.Prime] :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ContainsAbove S l := by sorry
