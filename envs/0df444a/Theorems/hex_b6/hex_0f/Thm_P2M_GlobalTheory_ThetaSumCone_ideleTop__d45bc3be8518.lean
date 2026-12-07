-- Prove2me | Theorems.hex_b6.hex_0f.Thm_P2M_GlobalTheory_ThetaSumCone_ideleTop__d45bc3be8518
-- name    : P2M_GlobalTheory_ThetaSumCone_ideleTop__d45bc3be8518
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:06:13.743567+00:00
-- url     : https://prove2.me/theorems/b60f06c9-39a0-5917-9713-aec6281535cb
-- title:
--   P2 M Global Theory Theta Sum Cone idele Top  d45bc3be8518: P2 M Global Theory Theta Sum Cone idele Top  d45bc3be8518
-- statement:
--   The P2 M Global Theory Theta Sum Cone idele Top  d45bc3be8518 construction uses the P2 M Global Theory Theta Sum Cone idele Top  d45bc3be8518 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarStabilizer.lean#L71-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarStabilizer.lean#L71-L87

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteAndIsInvInvariantOfContinuousIntegrab
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_02.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizerStatement
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosureStatement
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_b5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralIdeleMajorantFiniteStatement
import Definitions.hex_51.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarMeasureUnfoldStatement
import Definitions.hex_fa.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEvaluationTripleCaseA
import Definitions.hex_8e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThetaSumCone

theorem P2M_GlobalTheory_ThetaSumCone_ideleTop__d45bc3be8518 (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    IsTopologicalGroup (AE F E)ˣ ∧ LocallyCompactSpace (AE F E)ˣ ∧ SecondCountableTopology (AE F E)ˣ ∧
    T2Space (AE F E)ˣ := by sorry

alias «GlobalTheory».«ThetaSumCone».«ideleTop'» := P2M_GlobalTheory_ThetaSumCone_ideleTop__d45bc3be8518
