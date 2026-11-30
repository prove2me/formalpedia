-- Prove2me | Theorems.hex_c1.hex_0c.Thm_P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_of_le__e4888ec2b7ee
-- name    : P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_of_le__e4888ec2b7ee
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:30:51.649357+00:00
-- url     : https://prove2.me/theorems/c10ca7b2-b179-542c-90c4-decf5a381c6c
-- title:
--   P2 M Reciprocity Theory Discrete Groups Local Class Field finite Dimensional of le  e4888ec2b7ee: P2 M Reciprocity Theory Discrete Groups Local Class Field finite Dimensional of le  e4888ec2b7ee
-- statement:
--   The P2 M Reciprocity Theory Discrete Groups Local Class Field finite Dimensional of le  e4888ec2b7ee construction uses the P2 M Reciprocity Theory Discrete Groups Local Class Field finite Dimensional of le  e4888ec2b7ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/BrBound.lean#L161-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/BrBound.lean#L161-L163

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_ff.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfResEqZeroOfCoprime
import Definitions.hex_51.hex_0a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}

theorem P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_of_le__e4888ec2b7ee {K' : IntermediateField ℚ_[p] (PadicAlgCl p)} (h : K' ≤ L)
    (hL : FiniteDimensional ℚ_[p] L) : FiniteDimensional ℚ_[p] K' := by sorry

alias «ReciprocityTheory».«DiscreteGroups».«LocalClassField».«finiteDimensional_of_le'» := P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_of_le__e4888ec2b7ee
