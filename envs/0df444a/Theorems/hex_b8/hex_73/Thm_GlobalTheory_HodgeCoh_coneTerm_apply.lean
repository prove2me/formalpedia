-- Prove2me | Theorems.hex_b8.hex_73.Thm_GlobalTheory_HodgeCoh_coneTerm_apply
-- name    : GlobalTheory.HodgeCoh.coneTerm_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:06:59.519595+00:00
-- url     : https://prove2.me/theorems/b87370cc-0aa0-5cb2-afd1-eef66e2f72c1
-- title:
--   Hodge Coh: cone Term apply
-- statement:
--   The Hodge Coh construction uses the cone Term apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ConeClZeroBijective.lean#L125-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ConeClZeroBijective.lean#L125-L126

import Mathlib
import Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullTotMemBTot
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
import Theorems.hex_98.hex_70.Thm_GlobalTheory_CechDR_SemiHom_of_algHom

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

theorem GlobalTheory.HodgeCoh.coneTerm_apply {q : ℕ} (ω : Om R B q) (s : ComposableArrows C 0) :
    coneTerm e q ω s = (SemiHom.of_algHom (e (s.obj (Fin.last 0)))).mOm q ω := by sorry
