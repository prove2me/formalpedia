-- Prove2me | Theorems.hex_be.hex_86.Thm_P2M_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_fin_toBlocks___8c760d42b562
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_fin_toBlocks___8c760d42b562
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:29:12.905624+00:00
-- url     : https://prove2.me/theorems/be867458-2c36-59ce-9d06-acf254427713
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KSing Unitary Group Basics fin to Blocks   8c760d42b562: P2 M Positivity Theory Siegel Weil Formula KSing Unitary Group Basics fin to Blocks   8c760d42b562
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KSing Unitary Group Basics fin to Blocks   8c760d42b562 construction uses the P2 M Positivity Theory Siegel Weil Formula KSing Unitary Group Basics fin to Blocks   8c760d42b562 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SingularHermitian/MatrixEqFrameConjugate.lean#L221-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SingularHermitian/MatrixEqFrameConjugate.lean#L221-L222

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Definitions.hex_8c.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DZTranspose
import Definitions.hex_f5.hex_d8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SingularHermitian_MatrixEqFrameConjugate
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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KSing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
set_option linter.unusedSectionVars false
open PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics

theorem P2M_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_fin_toBlocks___8c760d42b562 {n : ℕ} (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)) :
    finOne F • X.toBlocks₁₂ = (finOne F • X).toBlocks₁₂ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KSing».«UnitaryGroupBasics».«fin_toBlocks₁₂» := P2M_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_fin_toBlocks___8c760d42b562
