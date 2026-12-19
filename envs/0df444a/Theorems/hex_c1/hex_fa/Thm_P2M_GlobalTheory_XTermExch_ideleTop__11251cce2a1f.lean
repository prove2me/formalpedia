-- Prove2me | Theorems.hex_c1.hex_fa.Thm_P2M_GlobalTheory_XTermExch_ideleTop__11251cce2a1f
-- name    : P2M_GlobalTheory_XTermExch_ideleTop__11251cce2a1f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T23:00:15.184508+00:00
-- url     : https://prove2.me/theorems/c1fa8d86-5f94-5db4-9ff6-112e235ab876
-- title:
--   P2 M Global Theory XTerm Exch idele Top  11251cce2a1f: P2 M Global Theory XTerm Exch idele Top  11251cce2a1f
-- statement:
--   The P2 M Global Theory XTerm Exch idele Top  11251cce2a1f construction uses the P2 M Global Theory XTerm Exch idele Top  11251cce2a1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingConfigurationEigenIntegral.lean#L21-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingConfigurationEigenIntegral.lean#L21-L37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteAndIsInvInvariantOfContinuousIntegrab
import Definitions.hex_86.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarIntegralFormulaStatement
import Definitions.hex_b8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingAltBis
import Definitions.hex_4f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarStabilizerStatement
import Definitions.hex_e2.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationEigenIntegral
import Theorems.hex_b6.hex_0f.Thm_P2M_GlobalTheory_ThetaSumCone_ideleTop__d45bc3be8518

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
open GlobalTheory GlobalTheory.XTermExch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_XTermExch_ideleTop__11251cce2a1f (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    IsTopologicalGroup (AE F E)ˣ ∧ LocallyCompactSpace (AE F E)ˣ ∧ SecondCountableTopology (AE F E)ˣ ∧
    T2Space (AE F E)ˣ := by sorry

alias «GlobalTheory».«XTermExch».«ideleTop'» := P2M_GlobalTheory_XTermExch_ideleTop__11251cce2a1f
