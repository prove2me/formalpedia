-- Prove2me | Theorems.hex_6a.hex_15.Thm_LateralTheory_E_CechLevelsPf_psi_aug
-- name    : LateralTheory.E.CechLevelsPf.psi_aug
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:04:50.763233+00:00
-- url     : https://prove2.me/theorems/6a155fad-bbdc-5277-bb55-a4586c1cc588
-- title:
--   Cech Levels Pf: psi aug
-- statement:
--   The Cech Levels Pf construction uses the psi aug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevels/CechLevelsOf.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevels/CechLevelsOf.lean#L26-L33

import Definitions.hex_dc.hex_46.Def_Development_EtaleCohomology_EtaleSheaves_CechLevels
import Definitions.hex_8a.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_CechLevels_CechLevelsOf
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
open LateralTheory LateralTheory.E LateralTheory.E.CechLevelsPf

theorem LateralTheory.E.CechLevelsPf.psi_aug {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (I : Ideal A) :
    psi φ I ≫ cechAug _ = cechAug _ ≫ spMap (Ideal.Quotient.mk I) := by sorry
