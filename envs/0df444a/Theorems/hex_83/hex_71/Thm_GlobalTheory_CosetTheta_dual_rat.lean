-- Prove2me | Theorems.hex_83.hex_71.Thm_GlobalTheory_CosetTheta_dual_rat
-- name    : GlobalTheory.CosetTheta.dual_rat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T08:49:12.257929+00:00
-- url     : https://prove2.me/theorems/83718cda-5003-5a82-b202-5a626a03b805
-- title:
--   Coset Theta: dual rat
-- statement:
--   The Coset Theta construction uses the dual rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqMulThetaSumCoset.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqMulThetaSumCoset.lean#L36-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorCosetScaledIntegralEqRestrictedProduct
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerate
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_a8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantDistributionCharactersStatement
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiFinRat
import Definitions.hex_ac.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxLatticeDiscreteStatement
import Definitions.hex_f8.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxLatticeIsZlatticeStatement
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralTraceDualRationalStatement
import Definitions.hex_92.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMemScaledIffStatement
import Definitions.hex_86.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalApproxScaledStatement
import Definitions.hex_b0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxLatticeDualCharacterStatement
import Definitions.hex_55.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterDecomposeStatement
import Definitions.hex_43.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumCosetLatticeStatement
import Definitions.hex_f5.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqMulThetaSumCoset
import Theorems.hex_11.hex_37.Thm_GlobalTheory_BoxLattice_dual_rat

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
open scoped Classical
open GlobalTheory GlobalTheory.CosetTheta
open GlobalTheory.BoxLattice GlobalTheory.EvAdm

theorem GlobalTheory.CosetTheta.dual_rat : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (a : F), a ≠ 0 →
    ∀ μ : κ → mixedEmbedding.mixedSpace F, (∀ l ∈ boxLat F κ a, ∃ k : ℤ, GlobalTheory.VacLn.trPair F κ l μ = k) →
      ∃ z : κ → F, μ = ratInf F κ z := by sorry
