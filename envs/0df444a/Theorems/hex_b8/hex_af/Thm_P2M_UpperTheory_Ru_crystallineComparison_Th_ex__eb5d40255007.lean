-- Prove2me | Theorems.hex_b8.hex_af.Thm_P2M_UpperTheory_Ru_crystallineComparison_Th_ex__eb5d40255007
-- name    : P2M_UpperTheory_Ru_crystallineComparison_Th_ex__eb5d40255007
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:34.009049+00:00
-- url     : https://prove2.me/theorems/b8af8ac7-8810-52bf-8c4e-9efd41dbb47a
-- title:
--   P2 M Upper Theory Ru crystalline Comparison Th ex  eb5d40255007: P2 M Upper Theory Ru crystalline Comparison Th ex  eb5d40255007
-- statement:
--   The P2 M Upper Theory Ru crystalline Comparison Th ex  eb5d40255007 construction uses the P2 M Upper Theory Ru crystalline Comparison Th ex  eb5d40255007 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/TPullTMap.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/TPullTMap.lean#L78-L80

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

theorem P2M_UpperTheory_Ru_crystallineComparison_Th_ex__eb5d40255007 (P : C ⥤ Type) (S : ShortComplex (Coef C)) (h : S.ShortExact) (j : ℕ) :
    Function.Exact (tδ P S h j) (tMap P S.f (j + 1)) := by sorry

alias «UpperTheory».«Ru».«crystallineComparison».«Th».«ex₁» := P2M_UpperTheory_Ru_crystallineComparison_Th_ex__eb5d40255007
