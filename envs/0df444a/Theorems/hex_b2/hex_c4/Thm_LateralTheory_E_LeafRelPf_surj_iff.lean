-- Prove2me | Theorems.hex_b2.hex_c4.Thm_LateralTheory_E_LeafRelPf_surj_iff
-- name    : LateralTheory.E.LeafRelPf.surj_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:15.138623+00:00
-- url     : https://prove2.me/theorems/b2c438fa-2564-51dc-a3b4-92ef7d7db978
-- title:
--   Leaf Rel Pf: surj iff
-- statement:
--   The Leaf Rel Pf construction uses the surj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L133-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L133-L155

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
omit [HomologicalComplex.HasHomotopyCofiber φ]

theorem LateralTheory.E.LeafRelPf.surj_iff (n m : ℤ) (hm : m + 1 = n) :
    Function.Surjective (cpre (Cocycle.ofHom φ) M n n (zero_add n)) ↔
      ∀ a : Cochain A M n, δ n (n + 1) a = 0 → ∃ (c : Cochain B M n) (e : Cochain A M m),
        δ n (n + 1) c = 0 ∧ a = (Cochain.ofHom φ).comp c (zero_add n) + δ m n e := by sorry
