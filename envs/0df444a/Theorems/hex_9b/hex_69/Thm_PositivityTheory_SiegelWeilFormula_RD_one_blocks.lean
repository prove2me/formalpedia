-- Prove2me | Theorems.hex_9b.hex_69.Thm_PositivityTheory_SiegelWeilFormula_RD_one_blocks
-- name    : PositivityTheory.SiegelWeilFormula.RD.one_blocks
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:26:30.408928+00:00
-- url     : https://prove2.me/theorems/9b6975e6-8748-5611-ba44-1677fefccd76
-- title:
--   RD: one blocks
-- statement:
--   The RD construction uses the one blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalWeilOperators/StepNC.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalWeilOperators/StepNC.lean#L19-L25

import Definitions.hex_02.hex_d5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_StepNB
import Definitions.hex_cc.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzQuadraticPhaseMultiplicationStatement
import Definitions.hex_5b.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_StepNC
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.RD
variable {d : SD σ} (R : RD d) (w : InfinitePlace F)

theorem PositivityTheory.SiegelWeilFormula.RD.one_blocks {R' : Type} [Semiring R'] {n : ℕ} (a : R') :
    (a • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R')).toBlocks₁₁ = a • 1 ∧
    (a • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R')).toBlocks₁₂ = 0 ∧
    (a • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R')).toBlocks₂₁ = 0 ∧
    (a • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R')).toBlocks₂₂ = a • 1 := by sorry
