-- Prove2me | Theorems.hex_b1.hex_00.Thm_GlobalTheory_HodgeCoh_coneCl_eq_zero_iff
-- name    : GlobalTheory.HodgeCoh.coneCl_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:07:18.11235+00:00
-- url     : https://prove2.me/theorems/b1005b9f-2823-5d91-b6a9-9ab88658fa39
-- title:
--   Hodge Coh: cone Cl eq zero iff
-- statement:
--   The Hodge Coh construction uses the cone Cl eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ConeClZeroBijective.lean#L189-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ConeClZeroBijective.lean#L189-L199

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
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  {C : Type u} [Category.{v} C] {F : C ⥤ CommAlgCat.{0} R}
  (e : ∀ T : C, B →ₐ[R] F.obj T) (he : ∀ ⦃T T' : C⦄ (φ : T ⟶ T') (b : B), mp F φ (e T b) = e T' b)
variable {T₀ : C} (hb : Function.Bijective (e T₀))
include hb

theorem GlobalTheory.HodgeCoh.coneCl_eq_zero_iff {n : ℕ} (ω : LinearMap.ker (dOm R B (n + 1))) :
    coneCl e he (n + 1) ω = 0 ↔ ∃ η, dOm R B n η = ω.1 := by sorry
