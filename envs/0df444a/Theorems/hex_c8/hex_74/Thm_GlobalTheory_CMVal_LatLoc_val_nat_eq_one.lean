-- Prove2me | Theorems.hex_c8.hex_74.Thm_GlobalTheory_CMVal_LatLoc_val_nat_eq_one
-- name    : GlobalTheory.CMVal.LatLoc.val_nat_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:36:11.23629+00:00
-- url     : https://prove2.me/theorems/c874baf9-c8e4-5332-b899-bb0cc8464a34
-- title:
--   Lat Loc: val nat eq one
-- statement:
--   The Lat Loc construction uses the val nat eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLatticeOrderCoprimeIndex.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLatticeOrderCoprimeIndex.lean#L22-L29

import Mathlib
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicRingClassLatticeOneEqOrder
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_f5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLatticeOrderCoprimeIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex GlobalTheory.CMVal.Euler
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatLoc
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CMVal.LatLoc.val_nat_eq_one {n : ℕ} {w : HeightOneSpectrum (𝓞 E)} (hw : (n : 𝓞 E) ∉ w.asIdeal) :
    Valued.v ((n : Af E) w) = 1 := by sorry
