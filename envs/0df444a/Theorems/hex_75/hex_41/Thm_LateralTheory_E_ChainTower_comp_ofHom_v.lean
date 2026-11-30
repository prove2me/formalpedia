-- Prove2me | Theorems.hex_75.hex_41.Thm_LateralTheory_E_ChainTower_comp_ofHom_v
-- name    : LateralTheory.E.ChainTower.comp_ofHom_v
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:09:34.974147+00:00
-- url     : https://prove2.me/theorems/75415e36-8467-4479-a8a9-6ed22f97cf71
-- title:
--   Chain Tower: comp of Hom v
-- statement:
--   The Chain Tower construction uses the comp of Hom v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L68-L70

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.LeafRelPf
open LateralTheory LateralTheory.E LateralTheory.E.ChainTower
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]

theorem LateralTheory.E.ChainTower.comp_ofHom_v {A B M : CochainComplex C ℤ} (φ : A ⟶ B) {n : ℤ} (z : Cochain B M n) (p q : ℤ) (h : p + n = q) :
    ((Cochain.ofHom φ).comp z (zero_add n)).v p q h = φ.f p ≫ z.v p q h := by sorry
