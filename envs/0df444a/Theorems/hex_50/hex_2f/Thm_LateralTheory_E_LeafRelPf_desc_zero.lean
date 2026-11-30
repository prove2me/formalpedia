-- Prove2me | Theorems.hex_50.hex_2f.Thm_LateralTheory_E_LeafRelPf_desc_zero
-- name    : LateralTheory.E.LeafRelPf.desc_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:28:15.537479+00:00
-- url     : https://prove2.me/theorems/502f4c59-09b2-5884-a30c-c1755b648658
-- title:
--   Leaf Rel Pf: desc zero
-- statement:
--   The Leaf Rel Pf construction uses the desc zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L27-L29

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafRelPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {A B : CochainComplex C ℤ} (φ : A ⟶ B)
  [HomologicalComplex.HasHomotopyCofiber φ] (M : CochainComplex C ℤ)

theorem LateralTheory.E.LeafRelPf.desc_zero {m n : ℤ} (h : m + 1 = n) :
    mappingCone.descCochain φ (0 : Cochain A M m) (0 : Cochain B M n) h = 0 := by sorry
