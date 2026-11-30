-- Prove2me | Theorems.hex_77.hex_ae.Thm_LateralTheory_E_LeafRelPf_desc_eq_zero_iff
-- name    : LateralTheory.E.LeafRelPf.desc_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:32.927988+00:00
-- url     : https://prove2.me/theorems/77ae5087-10ca-5b0d-a98b-adfea915f273
-- title:
--   Leaf Rel Pf: desc eq zero iff
-- statement:
--   The Leaf Rel Pf construction uses the desc eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L31-L33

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

theorem LateralTheory.E.LeafRelPf.desc_eq_zero_iff {m n : ℤ} (h : m + 1 = n) (α : Cochain A M m) (β : Cochain B M n) :
    mappingCone.descCochain φ α β h = 0 ↔ α = 0 ∧ β = 0 := by sorry
