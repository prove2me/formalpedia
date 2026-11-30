-- Prove2me | Theorems.hex_7e.hex_10.Thm_LateralTheory_E_LeafRelPf_core_inj
-- name    : LateralTheory.E.LeafRelPf.core_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:28.34734+00:00
-- url     : https://prove2.me/theorems/7e10319c-d9d8-556f-bb5f-dbc3bea8576f
-- title:
--   Leaf Rel Pf: core inj
-- statement:
--   The Leaf Rel Pf construction uses the core inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L41-L49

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

theorem LateralTheory.E.LeafRelPf.core_inj (d p : ℤ) (hp : p + 1 = d)
    (hE : ∀ z : Cochain (mappingCone φ) M d, δ d (d + 1) z = 0 → ∃ y : Cochain (mappingCone φ) M p, δ p d y = z)
    (b : Cochain B M d) (hb : δ d (d + 1) b = 0) (g : Cochain A M p)
    (hg : δ p d g = (Cochain.ofHom φ).comp b (zero_add d)) : ∃ y : Cochain B M p, δ p d y = b := by sorry
