-- Prove2me | Theorems.hex_b2.hex_86.Thm_GlobalTheory_T_exists_periodIdeal_local_generator_at_split_point
-- name    : GlobalTheory.T.exists_periodIdeal_local_generator_at_split_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:29:46.595754+00:00
-- url     : https://prove2.me/theorems/b28696e0-8093-5a62-b00f-610113fa0522
-- title:
--   T: exists period Ideal local generator at split point
-- statement:
--   The T construction uses the exists period Ideal local generator at split point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPeriodIdealLocalGeneratorAtSplitPointStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPeriodIdealLocalGeneratorAtSplitPointStatement.lean#L11-L12

import Mathlib
import Definitions.hex_c0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPeriodIdealLocalGeneratorAtSplitPoint
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TiedAt
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_6e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSelfDualLatticeSplitPlaceDecomposition
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_5b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIdempotentMulIdemSumEqZeroOfNotMem
import Definitions.hex_75.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSplitPlaceHermitianFrameGLEmbedding
import Definitions.hex_99.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPeriodIdealLocalGeneratorAtSplitPointStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.AdForm GlobalTheory.LocMod
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_periodIdeal_local_generator_at_split_point : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (q : GlobalTheory.FinPl.SplitPt D k), ∃ a₀ ∈ (D.host.AA : Set D.host.E), q.pr (incA D a₀) ≠ 0 ∧ ∀ a ∈ (D.host.AA : Set D.host.E), q.pr (incA D a) / q.pr (incA D a₀) ∈ 𝒪[k] := by sorry
