-- Prove2me | Theorems.hex_ce.hex_7b.Thm_PositivityTheory_SiegelWeilFormula_Tpar_inFrame_mul
-- name    : PositivityTheory.SiegelWeilFormula.Tpar.inFrame_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:17:15.286846+00:00
-- url     : https://prove2.me/theorems/ce7be2b4-e0ef-5488-a825-e0b2821ca81f
-- title:
--   Tpar: in Frame mul
-- statement:
--   The Tpar construction uses the in Frame mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaParabolic/InvMulSelfMatrixDoubled.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaParabolic/InvMulSelfMatrixDoubled.lean#L63-L66

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_b4.hex_4b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SiegelWeilAnisoOf
import Definitions.hex_c5.hex_57.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SecLaw
import Definitions.hex_46.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaParabolic_InvMulSelfMatrixDoubled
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
variable {n : ℕ} {Y : Spc F E n}

theorem PositivityTheory.SiegelWeilFormula.Tpar.inFrame_mul {b : GL (Fin n ⊕ Fin n) E} {x : G2 σ Y} {N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)}
    (hx : inFrame b x = N) : mat2 x * incM F b.1 = incM F b.1 * N := by sorry
