-- Prove2me | Theorems.hex_85.hex_20.Thm_P2M_UpperTheory_Ru_crystallineComparison_Th_tPull_t__e65f4e3973dc
-- name    : P2M_UpperTheory_Ru_crystallineComparison_Th_tPull_t__e65f4e3973dc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:56.59825+00:00
-- url     : https://prove2.me/theorems/85205bf2-1d0f-5389-8adf-b464fa05470b
-- title:
--   P2 M Upper Theory Ru crystalline Comparison Th t Pull t  e65f4e3973dc: P2 M Upper Theory Ru crystalline Comparison Th t Pull t  e65f4e3973dc
-- statement:
--   The P2 M Upper Theory Ru crystalline Comparison Th t Pull t  e65f4e3973dc construction uses the P2 M Upper Theory Ru crystalline Comparison Th t Pull t  e65f4e3973dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/TPullTMap.lean#L82-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/TPullTMap.lean#L82-L110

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

theorem P2M_UpperTheory_Ru_crystallineComparison_Th_tPull_t__e65f4e3973dc {Q P : C ⥤ Type} (u : Q ⟶ P) (S : ShortComplex (Coef C)) (h : S.ShortExact) (j : ℕ) (x : TH P S.X₃ j) :
    tPull u S.X₁ (j + 1) (tδ P S h j x) = tδ Q S h j (tPull u S.X₃ j x) := by sorry

alias «UpperTheory».«Ru».«crystallineComparison».«Th».«tPull_tδ» := P2M_UpperTheory_Ru_crystallineComparison_Th_tPull_t__e65f4e3973dc
