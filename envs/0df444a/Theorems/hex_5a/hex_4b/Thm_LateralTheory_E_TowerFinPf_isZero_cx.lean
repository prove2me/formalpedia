-- Prove2me | Theorems.hex_5a.hex_4b.Thm_LateralTheory_E_TowerFinPf_isZero_cx
-- name    : LateralTheory.E.TowerFinPf.isZero_cx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:56:03.328575+00:00
-- url     : https://prove2.me/theorems/5a4b2226-6830-555b-a76d-16acf1dc240e
-- title:
--   Tower Fin Pf: is Zero cx
-- statement:
--   The Tower Fin Pf construction uses the is Zero cx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TowerFinPf.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TowerFinPf.lean#L33-L36

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_7b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_TowerFinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Category Pretriangulated GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open LateralTheory LateralTheory.E LateralTheory.E.TowerFinPf
variable (R : Type) [CommRing R] (F : Shv R) (n : ℤ)

theorem LateralTheory.E.TowerFinPf.isZero_cx {K : Cx R} (h : ∀ i, IsZero (K.X i)) : IsZero K := by sorry
