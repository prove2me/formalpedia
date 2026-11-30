-- Prove2me | Theorems.hex_c7.hex_c7.Thm_LateralTheory_E_LevelsGenPf_lq_hl
-- name    : LateralTheory.E.LevelsGenPf.lq_hl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:25:59.669008+00:00
-- url     : https://prove2.me/theorems/c7c71240-12ee-5858-ae7f-625f769678f4
-- title:
--   Levels Gen Pf: lq hl
-- statement:
--   The Levels Gen Pf construction uses the lq hl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpectrumLimits.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpectrumLimits.lean#L42-L47

import Definitions.hex_15.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration_LevelsOfGen
import Definitions.hex_0d.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_SpectrumLimits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LevelsGenPf
open LateralTheory.E.CechLevelsPf LateralTheory.E.LevelsPf

theorem LateralTheory.E.LevelsGenPf.lq_hl {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] (φ : A →+* A') (χ : A →+* B) {ι : Type}
  (l : ι → (A' →+* B)) (hl : ∀ i, (l i).comp φ = χ) (I : Ideal A) (i : ι) :
    (lq φ χ (l i) (hl i) I).comp (qm φ I) = qm χ I := by sorry
