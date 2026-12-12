-- Prove2me | Theorems.hex_b8.hex_5d.Thm_GlobalTheory_DblUnitaryBox_integrable_normSq
-- name    : GlobalTheory.DblUnitaryBox.integrable_normSq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:06:18.000665+00:00
-- url     : https://prove2.me/theorems/b85d01f1-7e0c-5454-b47d-bc563c44d8ca
-- title:
--   Dbl Unitary Box: integrable norm Sq
-- statement:
--   The Dbl Unitary Box construction uses the integrable norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairLatticeTheta.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairLatticeTheta.lean#L50-L52

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_c6.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergInvariantAdmissibleFormEqMulDiagonalInStatement
import Definitions.hex_d4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompGlInvHaar
import Definitions.hex_92.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGlEmbeddingEquivariant
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetGramOfHermitianSelfDualLatticeSpace
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_1a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumHeisenbergLine
import Definitions.hex_e1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergEigenDoubledCoordsProductFunction
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_47.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairLatticeTheta
import Theorems.hex_8f.hex_b1.Thm_GlobalTheory_Ker_ScalarProduct_integrable_normSq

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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblUnitaryBox
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
attribute [local instance high] GlobalTheory.DblUnitaryBox.measTup
attribute [local instance] GlobalTheory.DblUnitaryBox.borelTup

theorem GlobalTheory.DblUnitaryBox.integrable_normSq (μ : Measure (κ → AF F)) (hμ : μ.IsAddHaarMeasure) {φ : (κ → AF F) → ℂ} (hφ : φ ∈ schA F κ) :
    Integrable (fun x => ‖φ x‖ ^ 2) μ := by sorry
