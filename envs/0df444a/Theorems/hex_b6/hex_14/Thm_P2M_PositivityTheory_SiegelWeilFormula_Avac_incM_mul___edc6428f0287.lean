-- Prove2me | Theorems.hex_b6.hex_14.Thm_P2M_PositivityTheory_SiegelWeilFormula_Avac_incM_mul___edc6428f0287
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Avac_incM_mul___edc6428f0287
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:52:17.555624+00:00
-- url     : https://prove2.me/theorems/b614448f-8d11-50ac-96e6-e8123aa1871a
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Avac inc M mul   edc6428f0287: P2 M Positivity Theory Siegel Weil Formula Avac inc M mul   edc6428f0287
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Avac inc M mul   edc6428f0287 construction uses the P2 M Positivity Theory Siegel Weil Formula Avac inc M mul   edc6428f0287 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/IsParOfFrame.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/IsParOfFrame.lean#L20-L21

import Definitions.hex_64.hex_2c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_ParabolicThetaScalar
import Definitions.hex_8c.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSplitting_SplitW
import Definitions.hex_61.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSplitting_SplitP
import Definitions.hex_e7.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IsParOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.Doubling (absE)
local notation:70 X:70 " ⬝ " Y:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid X Y
omit [NumberField E]

theorem P2M_PositivityTheory_SiegelWeilFormula_Avac_incM_mul___edc6428f0287 {a b c : Type} [Fintype b] (X : Matrix a b E) (Y : Matrix b c E) :
    incM F (X ⬝ Y) = incM F X ⬝ incM F Y := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Avac».«incM_mul''» := P2M_PositivityTheory_SiegelWeilFormula_Avac_incM_mul___edc6428f0287
