-- Prove2me | Theorems.hex_a0.hex_56.Thm_LateralTheory_E_ChainTower_tower
-- name    : LateralTheory.E.ChainTower.tower
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:08:41.572141+00:00
-- url     : https://prove2.me/theorems/a056b2c2-84ca-5119-b407-ab070ea43b3d
-- title:
--   Chain Tower: tower
-- statement:
--   The Chain Tower construction uses the tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L130-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L130-L145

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

theorem LateralTheory.E.ChainTower.tower {A B : CochainComplex C ℤ} (φ : A ⟶ B) (M : CochainComplex C ℤ) (hM : ∀ q < 0, IsZero (M.X q))
    (hA : ∀ q, 0 < q → IsZero (A.X q)) (hB : ∀ q, 0 < q → IsZero (B.X q)) (k m n : ℤ) (hk : k + 1 = m) (hm : m + 1 = n)
    (hE : ∀ p : ℕ, El (φ.f (-(p : ℤ))) M (-(p : ℤ) + k) (-(p : ℤ) + m) (-(p : ℤ) + n)) : Rl φ M k m n := by sorry
