-- Prove2me | Theorems.hex_80.hex_22.Thm_PositivityTheory_SiegelWeilFormula_Tpar_incM_mul
-- name    : PositivityTheory.SiegelWeilFormula.Tpar.incM_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:18:05.205586+00:00
-- url     : https://prove2.me/theorems/802205c3-6f59-5d26-a524-141bc3ff2ebc
-- title:
--   Tpar: inc M mul
-- statement:
--   The Tpar construction uses the inc M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaParabolic/InvMulSelfMatrixDoubled.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaParabolic/InvMulSelfMatrixDoubled.lean#L18-L19

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_b4.hex_4b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SiegelWeilAnisoOf
import Definitions.hex_c5.hex_57.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SecLaw
import Definitions.hex_46.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaParabolic_InvMulSelfMatrixDoubled
import Theorems.hex_5b.hex_8f.Thm_GlobalTheory_ThK_Dbl_incM_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Tpar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.Tpar.incM_mul {p q r : Type} [Fintype q] (M : Matrix p q E) (N : Matrix q r E) :
    incM F (M * N) = incM F M * incM F N := by sorry
