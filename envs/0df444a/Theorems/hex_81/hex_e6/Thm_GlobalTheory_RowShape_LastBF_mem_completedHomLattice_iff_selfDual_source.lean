-- Prove2me | Theorems.hex_81.hex_e6.Thm_GlobalTheory_RowShape_LastBF_mem_completedHomLattice_iff_selfDual_source
-- name    : GlobalTheory.RowShape.LastBF.mem_completedHomLattice_iff_selfDual_source
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:12:22.151082+00:00
-- url     : https://prove2.me/theorems/81e6c968-4955-5f21-b880-793872e57d00
-- title:
--   Last BF: mem completed Hom Lattice iff self Dual source
-- statement:
--   The Last BF construction uses the mem completed Hom Lattice iff self Dual source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselLastVectorMemHomLatticeIffIntegral.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselLastVectorMemHomLatticeIffIntegral.lean#L29-L48

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_62.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TiltSc
import Definitions.hex_b4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegLineLatticeAndBesselCoreLatticeSelfDualSplit
import Definitions.hex_10.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbeddingColumnLatticeIff
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanSingletonMulIdealCompletionIff
import Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAdjYZeroMulVec
import Definitions.hex_2f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselLastVectorMemHomLatticeIffIntegral
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped TensorProduct nonZeroDivisors
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.RowShape GlobalTheory.RowShape.LastBF
open GlobalTheory.GoodPos GlobalTheory.FinPl.LatMem
variable {D : D7}

theorem GlobalTheory.RowShape.LastBF.mem_completedHomLattice_iff_selfDual_source {S T : HSp D} {LS : Lat S} (LT : Lat T) (hS : IsSelfDualC S LS) (P : Pl D → Prop) (u : WO S T) :
    u ∈ latO S T (LS : Set _) (LT : Set _) P ↔
      MxAt P u ∧ ∀ y ∈ latV S LS P, Matrix.mulVec (show Matrix (Fin T.rank) (Fin S.rank) (AE D) from u) y ∈ latA T LT P := by sorry
