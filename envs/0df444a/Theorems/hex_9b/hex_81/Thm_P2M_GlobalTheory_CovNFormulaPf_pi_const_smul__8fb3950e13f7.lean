-- Prove2me | Theorems.hex_9b.hex_81.Thm_P2M_GlobalTheory_CovNFormulaPf_pi_const_smul__8fb3950e13f7
-- name    : P2M_GlobalTheory_CovNFormulaPf_pi_const_smul__8fb3950e13f7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:49:18.340216+00:00
-- url     : https://prove2.me/theorems/9b819280-f453-5f4e-bed7-30ad7281cb20
-- title:
--   P2 M Global Theory Cov NFormula Pf pi const smul  8fb3950e13f7: P2 M Global Theory Cov NFormula Pf pi const smul  8fb3950e13f7
-- statement:
--   The P2 M Global Theory Cov NFormula Pf pi const smul  8fb3950e13f7 construction uses the P2 M Global Theory Cov NFormula Pf pi const smul  8fb3950e13f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeUnipotentIntegralNormalisedHaar.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeUnipotentIntegralNormalisedHaar.lean#L13-L19

import Mathlib
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_aa.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedFundDomainVolumeClassicalStatement
import Definitions.hex_72.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadical
import Definitions.hex_0b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeUnipotentIntegralNormalisedHaar
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LocWSOf Formalism.L2.SG.LoopTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovNFormulaPf

theorem P2M_GlobalTheory_CovNFormulaPf_pi_const_smul__8fb3950e13f7 {ι : Type} [Fintype ι] {α : Type} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    (c : NNReal) :
    Measure.pi (fun _ : ι => c • μ) = (c ^ Fintype.card ι) • Measure.pi (fun _ : ι => μ) := by sorry

alias «GlobalTheory».«CovNFormulaPf».«pi_const_smul'» := P2M_GlobalTheory_CovNFormulaPf_pi_const_smul__8fb3950e13f7
