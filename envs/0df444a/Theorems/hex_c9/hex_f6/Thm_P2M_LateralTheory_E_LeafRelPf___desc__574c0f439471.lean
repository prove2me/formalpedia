-- Prove2me | Theorems.hex_c9.hex_f6.Thm_P2M_LateralTheory_E_LeafRelPf___desc__574c0f439471
-- name    : P2M_LateralTheory_E_LeafRelPf___desc__574c0f439471
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:28:15.58403+00:00
-- url     : https://prove2.me/theorems/c9f6e4fa-d822-5845-958f-f63d5444b7d0
-- title:
--   P2 M Lateral Theory E Leaf Rel Pf   desc  574c0f439471: P2 M Lateral Theory E Leaf Rel Pf   desc  574c0f439471
-- statement:
--   The P2 M Lateral Theory E Leaf Rel Pf   desc  574c0f439471 construction uses the P2 M Lateral Theory E Leaf Rel Pf   desc  574c0f439471 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L12-L15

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

theorem P2M_LateralTheory_E_LeafRelPf___desc__574c0f439471 {m n : ℤ} (α : Cochain A M m) (β : Cochain B M n) (h : m + 1 = n) (n' : ℤ) (hn' : n + 1 = n') :
    δ n n' (mappingCone.descCochain φ α β h) = mappingCone.descCochain φ
      (δ m n α + n'.negOnePow • (Cochain.ofHom φ).comp β (zero_add n)) (δ n n' β) (by omega) := by sorry

alias «LateralTheory».«E».«LeafRelPf».«δ_desc'» := P2M_LateralTheory_E_LeafRelPf___desc__574c0f439471
