-- Prove2me | Theorems.hex_77.hex_ab.Thm_GlobalTheory_HodgeCoh_dTot_top
-- name    : GlobalTheory.HodgeCoh.dTot_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:51:38.416156+00:00
-- url     : https://prove2.me/theorems/77ab07dc-21aa-5629-8b6d-7a094613d313
-- title:
--   Hodge Coh: d Tot top
-- statement:
--   The Hodge Coh construction uses the d Tot top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ConeClZeroBijective.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ConeClZeroBijective.lean#L110-L112

import Mathlib
import Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullTotMemBTot
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory KaehlerDifferential
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable (F : C ⥤ CommAlgCat.{0} R)
variable {F}

theorem GlobalTheory.HodgeCoh.dTot_top {n : ℕ} (c : Tot F n) (h : 0 + (n + 1) = n + 1) :
    dTot F n c ⟨(0, n + 1), h⟩ = dV F 0 n (c ⟨(0, n), zero_add n⟩) := by sorry
