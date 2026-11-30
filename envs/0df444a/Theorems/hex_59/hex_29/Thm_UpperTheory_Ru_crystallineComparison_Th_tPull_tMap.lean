-- Prove2me | Theorems.hex_59.hex_29.Thm_UpperTheory_Ru_crystallineComparison_Th_tPull_tMap
-- name    : UpperTheory.Ru.crystallineComparison.Th.tPull_tMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:24.203269+00:00
-- url     : https://prove2.me/theorems/59299920-7b9d-5b4d-bb08-285c464f3ef5
-- title:
--   Th: t Pull t Map
-- statement:
--   The Th construction uses the t Pull t Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/TPullTMap.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/TPullTMap.lean#L34-L37

import Definitions.hex_13.hex_48.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_ZeroPull
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_14.hex_32.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TPullTMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.Th
variable {C : Type 1} [Category.{0} C]

theorem UpperTheory.Ru.crystallineComparison.Th.tPull_tMap {Q P : C ⥤ Type} (u : Q ⟶ P) {F G : Coef C} (α : F ⟶ G) (j : ℕ) (x : TH P F j) :
    tPull u G j (tMap P α j x) = tMap Q α j (tPull u F j x) := by sorry
