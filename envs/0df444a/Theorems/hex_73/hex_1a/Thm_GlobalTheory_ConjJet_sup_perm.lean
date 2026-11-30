-- Prove2me | Theorems.hex_73.hex_1a.Thm_GlobalTheory_ConjJet_sup_perm
-- name    : GlobalTheory.ConjJet.sup_perm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:31.246965+00:00
-- url     : https://prove2.me/theorems/731a8b8e-e338-5923-9211-671639c486ce
-- title:
--   Conj Jet: sup perm
-- statement:
--   The Conj Jet construction uses the sup perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/VacuumTranslateConjugateJetBound.lean#L280-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/VacuumTranslateConjugateJetBound.lean#L280-L294

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_d0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCoeffMonomial
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_a0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SupLeEuclidean
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_b1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwinerSelfDualVacuumIsVacuum
import Definitions.hex_16.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumTranslateConjugateJetBound
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ConjJet

theorem GlobalTheory.ConjJet.sup_perm (D : D7) (hg : admG1 D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (hc : Crv D cc δ)
    (T : Tor D) (π : Equiv.Perm D.what₂.Tau) (hL : T.abelian₂ = lamOf D cc δ)
    (hE : ∀ τ x, T.emb τ x = embT D (π τ) x) (N N' : ℕ) (L L') (h1 : SD D L) (h2 : SD D L')
    (G : VC D N N' → ℂ) (hG : G ∈ Th D T L L') (y z : VC D N N') :
    ‖U D T y G z‖ ^ 2 ≤ 3 * (2 * ((fF D * N * N' : ℕ) : ℝ) * D.host.rdE + 1) ^ (fF D * N * N') *
      normSq D T (La D T L L') G * Real.exp (Real.pi * (Hf D T z z).re) := by sorry
