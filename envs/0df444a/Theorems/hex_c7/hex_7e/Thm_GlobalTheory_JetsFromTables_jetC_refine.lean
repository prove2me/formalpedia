-- Prove2me | Theorems.hex_c7.hex_7e.Thm_GlobalTheory_JetsFromTables_jetC_refine
-- name    : GlobalTheory.JetsFromTables.jetC_refine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:26:22.73503+00:00
-- url     : https://prove2.me/theorems/c77e5928-c0ab-5faf-af4c-95a2a4e64d85
-- title:
--   Jets From Tables: jet C refine
-- statement:
--   The Jets From Tables construction uses the jet C refine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaJetIntegralityTypePrimeOfSplitTableBound.lean#L51-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaJetIntegralityTypePrimeOfSplitTableBound.lean#L51-L66

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_17.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemRatIdxOfJetsRatDeg
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetLossOfFamilyFacts
import Definitions.hex_b2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumJetsTranslate
import Definitions.hex_cf.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeBadPrimesLevelsHypothesesProofStatement
import Definitions.hex_fb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceOverPInducedByAlgebraicPadicEmbeddingStatement
import Definitions.hex_8e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceExtendsToIso
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
import Definitions.hex_19.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffInLetters
import Definitions.hex_09.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterTrivialNearOne
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmooth
import Definitions.hex_58.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyNonzeroThetaVectorsNumberField
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelConstantExponentsFinite
import Definitions.hex_0d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotDvdDiscrHost
import Definitions.hex_69.hex_49.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_EntryG
import Definitions.hex_80.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaJetIntegralityTypePrimeOfSplitTableBound
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f6.hex_78.Thm_GlobalTheory_DatumJets_map_jetSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.AtG
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recFields recPrimes recSeam HostTie AnTie badS)
open GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable (jetSum RatIdx)
open GlobalTheory.DatumJets (SplitSet map_jetSum)
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.JetsFromTables
variable {X : Fields} (A : Amb X) {a b : ℕ} {S : Finset (HeightOneSpectrum (𝓞 X.E))}
  {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}

theorem GlobalTheory.JetsFromTables.jetC_refine (hLa : A.LaHyp a b S) (hE : A.ESmooth a b) {M c k : ℕ} (hM : 0 < M) (hc : 0 < c) (hk : 0 < k) {x : HomE X.E a b}
    (hR : InRange S M (c * k) N N' x) (m : DVar X.Tau a b →₀ ℕ) :
    jetC A.cD (A.thInd S N N' c x) m =
      latSum (mulLat c (homAt S N N')) (mulLat (c * k) (homAt S N N')) fun y => jetC A.cD (A.thInd S N N' (c * k) (x + y)) m := by sorry
