-- Prove2me | Theorems.hex_c7.hex_a2.Thm_P2M_UpperTheory_Ru_crystallineComparison_Th_t__spec_b74818c425ce
-- name    : P2M_UpperTheory_Ru_crystallineComparison_Th_t__spec_b74818c425ce
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:07.190365+00:00
-- url     : https://prove2.me/theorems/c7a28e71-7fb8-51b9-ae63-c64bafb161bb
-- title:
--   P2 M Upper Theory Ru crystalline Comparison Th t  spec b74818c425ce: P2 M Upper Theory Ru crystalline Comparison Th t  spec b74818c425ce
-- statement:
--   The P2 M Upper Theory Ru crystalline Comparison Th t  spec b74818c425ce construction uses the P2 M Upper Theory Ru crystalline Comparison Th t  spec b74818c425ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/TPullTMap.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/TPullTMap.lean#L68-L72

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

theorem P2M_UpperTheory_Ru_crystallineComparison_Th_t__spec_b74818c425ce (P : C ⥤ Type) (S : ShortComplex (Coef C)) (h : S.ShortExact) (n : ℕ)
    (y : (cx (elF P (zm S.X₂))).X n) (x : (cx (elF P (zm S.X₁))).X (n + 1)) (hz) (hx)
    (e : (elCoef P (zmMap S.f)).hom.f (n + 1) x = (cx (elF P (zm S.X₂))).d n y) :
    tδ P S h n ((cx (elF P (zm S.X₃))).cls ((elCoef P (zmMap S.g)).hom.f n y) hz) = (cx (elF P (zm S.X₁))).cls x hx := by sorry

alias «UpperTheory».«Ru».«crystallineComparison».«Th».«tδ_spec» := P2M_UpperTheory_Ru_crystallineComparison_Th_t__spec_b74818c425ce
