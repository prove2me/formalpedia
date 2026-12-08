-- Prove2me | Theorems.hex_7e.hex_5e.Thm_GlobalTheory_IwaIdeals_mul_mem_intAt_of_intRing
-- name    : GlobalTheory.IwaIdeals.mul_mem_intAt_of_intRing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:31:16.484483+00:00
-- url     : https://prove2.me/theorems/7e5eb163-c23c-5298-ad4d-b14e55de64c9
-- title:
--   Iwa Ideals: mul mem int At of int Ring
-- statement:
--   The Iwa Ideals construction uses the mul mem int At of int Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeHyperbolicLineIdealsAtPlace.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeHyperbolicLineIdealsAtPlace.lean#L97-L99

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IwaIdeals
variable {D : D7}

theorem GlobalTheory.IwaIdeals.mul_mem_intAt_of_intRing {P : Pl D → Prop} {a b : AE D} (ha : a ∈ GlobalTheory.RamLine.intRing D) (hb : b ∈ intAt D P) :
    a * b ∈ intAt D P := by sorry
