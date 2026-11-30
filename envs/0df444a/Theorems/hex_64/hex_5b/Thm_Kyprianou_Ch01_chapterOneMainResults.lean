-- Prove2me | Theorems.hex_64.hex_5b.Thm_Kyprianou_Ch01_chapterOneMainResults
-- name    : Kyprianou.Ch01.chapterOneMainResults
-- status  : Open
-- author  : @WillR
-- created : 2026-11-14T08:26:43.82521+00:00
-- url     : https://prove2.me/theorems/645b881e-fafa-47e8-a980-fbac6e14b8ee
-- title:
--   Chapter 1 main results across Lévy, compound Poisson, ruin, queueing, stopping and branching
-- statement:
--   Conjunctive certificate of every currently formalised Chapter 1 theorem target, covering source-exact Lévy–Khintchine, examples, insurance, queues, McKean optimal stopping and branching Laplace semigroup. None of the child assertions is assumed. This is an interim chapter root: omitted full gamma, inverse Gaussian and stable process constructions and certain remaining exercise results must be added before final mission approval.
-- source:
--   Kyprianou (2006), Chapter 1, pp. 1–32, provisional consolidation of the source-theorem ledger.

import Definitions.hex_7a.hex_3a.Def_Kyprianou_Ch01_ChapterCertification
set_option autoImplicit false
universe u v

theorem Kyprianou.Ch01.chapterOneMainResults :
    Kyprianou.Ch01.certificate_levyKhintchineLaw ∧
    Kyprianou.Ch01.certificate_levy_khintchine_process_exists ∧
    Kyprianou.Ch01.certificate_compoundPoissonCharExponent.{u} ∧
    Kyprianou.Ch01.certificate_compoundPoissonInfinitelyDivisible.{u} ∧
    Kyprianou.Ch01.certificate_frullani_complex ∧
    Kyprianou.Ch01.certificate_pollaczekKhintchineRuin.{u} ∧
    Kyprianou.Ch01.certificate_ruinDeficitIntegratedTail.{u} ∧
    Kyprianou.Ch01.certificate_lundbergBound.{u} ∧
    Kyprianou.Ch01.certificate_lundbergAsymptotic.{u} ∧
    Kyprianou.Ch01.certificate_mg1IdleOverloaded.{u} ∧
    Kyprianou.Ch01.certificate_mg1IdleCriticalAndLight.{u} ∧
    Kyprianou.Ch01.certificate_mg1StationaryWorkload.{u} ∧
    Kyprianou.Ch01.certificate_mg1UnboundedLimsup.{u} ∧
    Kyprianou.Ch01.certificate_mckeanBrownianPutOptimal.{u} ∧
    Kyprianou.Ch01.certificate_branchingLaplaceExponential ∧
    Kyprianou.Ch01.certificate_branchingLaplaceSemigroup ∧
    Kyprianou.Ch01.certificate_gammaLevyExponent ∧
    Kyprianou.Ch01.certificate_gammaProcessStrictIncreaseAndInfiniteActivity.{u} ∧
    Kyprianou.Ch01.certificate_inverseGaussianFirstPassageLaplace.{u} ∧
    Kyprianou.Ch01.certificate_inverseGaussianPassageLevySubordinator.{u} ∧
    Kyprianou.Ch01.certificate_strictStableTimeScaling.{u} ∧
    Kyprianou.Ch01.certificate_branchingLaplaceEvolution ∧
    Kyprianou.Ch01.certificate_independentLevySum.{u} ∧
    Kyprianou.Ch01.certificate_lampertiForwardClockRecovery.{u} ∧
    Kyprianou.Ch01.certificate_lampertiReverseClockRecovery.{u} ∧
    Kyprianou.Ch01.certificate_characteristicExponentialMartingale.{u} ∧
    Kyprianou.Ch01.certificate_brownianFirstPassageStableHalf.{u} ∧
    Kyprianou.Ch01.certificate_lampertiCompoundPoissonToBranchingLaw.{u} ∧
    Kyprianou.Ch01.certificate_geometricLawInfinitelyDivisible ∧
    Kyprianou.Ch01.certificate_geometricStoppedRandomWalkInfinitelyDivisible.{u} ∧
    Kyprianou.Ch01.certificate_stableGammaIntegral ∧
    Kyprianou.Ch01.certificate_randomWalkReversalLadderIdentity.{u} ∧
    Kyprianou.Ch01.certificate_mg1IdleRegulatorIdentity.{u} ∧
    Kyprianou.Ch01.certificate_lampertiBranchingToCompoundPoissonPathLaw.{u,v} ∧
    Kyprianou.Ch01.certificate_generalFrullaniImproper ∧
    Kyprianou.Ch01.certificate_stableAlphaOneCosineIntegral ∧
    Kyprianou.Ch01.certificate_stableAlphaAboveOneIntegral ∧
    Kyprianou.Ch01.certificate_inverseGaussianDensityLaplace ∧
    Kyprianou.Ch01.certificate_brownianDiscountedLowerPassage.{u} ∧
    Kyprianou.Ch01.certificate_queueLaplaceExponentStrictConvexAndRoot ∧
    Kyprianou.Ch01.certificate_queueExponentialMartingaleAndPassage.{u} ∧
    Kyprianou.Ch01.certificate_mckeanBarrierCalculusOptimality ∧
    Kyprianou.Ch01.certificate_stableAlphaOneLogPhase ∧
    Kyprianou.Ch01.certificate_inverseGaussianLevyExponent ∧
    Kyprianou.Ch01.certificate_firstWeakDescendingRenewalPotential.{u} ∧
    Kyprianou.Ch01.certificate_riskEmbeddedRandomWalkTails ∧
    Kyprianou.Ch01.certificate_exponentialAscendingLadderRenewal ∧
    Kyprianou.Ch01.certificate_brownianPassageHalfStableLevyProcess.{u} := by
  sorry
