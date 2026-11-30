-- Prove2me | Theorems.hex_a2.hex_c6.Thm_P2M_LateralTheory_E_ChainTower_V___02ff70c779a8
-- name    : P2M_LateralTheory_E_ChainTower_V___02ff70c779a8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:08:38.741158+00:00
-- url     : https://prove2.me/theorems/a2c64888-0169-53f1-914d-ec983058ecd1
-- title:
--   P2 M Lateral Theory E Chain Tower V   02ff70c779a8: P2 M Lateral Theory E Chain Tower V   02ff70c779a8
-- statement:
--   The P2 M Lateral Theory E Chain Tower V   02ff70c779a8 construction uses the P2 M Lateral Theory E Chain Tower V   02ff70c779a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L78-L81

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

theorem P2M_LateralTheory_E_ChainTower_V___02ff70c779a8 {A M : CochainComplex C ℤ} {m n : ℤ} (hm : m + 1 = n) (s : ℤ) (z : Cochain A M m) (hz : V s z) :
    V s (δ m n z) := by sorry

alias «LateralTheory».«E».«ChainTower».«V_δ» := P2M_LateralTheory_E_ChainTower_V___02ff70c779a8
