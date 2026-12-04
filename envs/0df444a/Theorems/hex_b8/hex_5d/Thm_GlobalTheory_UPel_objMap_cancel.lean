-- Prove2me | Theorems.hex_b8.hex_5d.Thm_GlobalTheory_UPel_objMap_cancel
-- name    : GlobalTheory.UPel.objMap_cancel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:47:50.851085+00:00
-- url     : https://prove2.me/theorems/b85dfaba-0729-5db3-b945-3620b9d26df4
-- title:
--   UPel: obj Map cancel
-- statement:
--   The UPel construction uses the obj Map cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LbIsoPullCompOfEq.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LbIsoPullCompOfEq.lean#L18-L39

import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoPullCompOfEq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.UPel

theorem GlobalTheory.UPel.objMap_cancel : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (D : GlobalTheory.UPel.Datum F) (p N : ℕ)
    (T X Y : Scheme.{0}) (t : T ⟶ Sp (D.OEp p)) (sX : X ⟶ Sp (D.OEp p)) (sY : Y ⟶ Sp (D.OEp p))
    (o : GlobalTheory.UPel.Obj D p N t) (o₁ : GlobalTheory.UPel.Obj D p N sX) (u : GlobalTheory.UPel.Obj D p N sY) (x : T ⟶ X) (π : X ⟶ Y),
    GlobalTheory.UPel.ObjMap o₁ u π → GlobalTheory.UPel.ObjMap o u (x ≫ π) → Nonempty (GlobalTheory.UPel.ObjMap o o₁ x) := by sorry
