-- Prove2me | Theorems.hex_c3.hex_2e.Thm_GlobalTheory_ArchFree_jet_jet_bound_fix
-- name    : GlobalTheory.ArchFree.jet.jet_bound_fix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:27:03.424184+00:00
-- url     : https://prove2.me/theorems/c32eb804-22bd-4b72-aba7-03a276ce8bde
-- title:
--   jet: jet bound fix
-- statement:
--   The jet construction uses the jet bound fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConjugateJetBoundVacuumTorsionTranslate.lean#L25-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConjugateJetBoundVacuumTorsionTranslate.lean#L25-L74

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_16.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumTranslateConjugateJetBound
import Definitions.hex_b1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwinerSelfDualVacuumIsVacuum
import Definitions.hex_d0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCoeffMonomial
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_f6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitaryStatement
import Definitions.hex_67.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLatticeStatement
import Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateGaloisRationalityCmPointsStatement
import Definitions.hex_48.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisDataExistsStatement
import Definitions.hex_fa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatibleStatement
import Definitions.hex_11.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugatesStatement
import Definitions.hex_93.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatioStatement
import Definitions.hex_bc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaVacuaConjugatesCmPointsStatement
import Definitions.hex_ac.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumNormConjCmPointsAllEmbeddingsStatement
import Definitions.hex_4c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateJetBoundVacuumTorsionTranslate
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_43.hex_fa.Thm_GlobalTheory_ConjJet_jet_bound_fix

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
open GlobalTheory GlobalTheory.ArchFree GlobalTheory.ArchFree.jet

theorem GlobalTheory.ArchFree.jet.jet_bound_fix (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (t0 : ℂ)
    (hc : Crv D cc δ) (ht : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0) (a d : ℕ) (L L')
    (h1 : SD D L) (h2 : SD D L') (hev : Even (a * d)) (G : VC D a d → ℂ)
    (hG : ThetaVectorUpToUnits D (tor0 D cc δ) t0 L L' G) (hGT : G ∈ Th D (tor0 D cc δ) L L')
    (y : VC D a d) (hy : LaQ D (tor0 D cc δ) L L' y)
    (n : D.what₂.Tau → ℕ) (B : ℝ) (hB : 1 ≤ B) (hn : ∀ τ, (n τ : ℝ) ≤ 2 * B)
    (ρ : Qbar →ₐ[ℚ] ℂ) (hρ : FixK D Qbar ρ) (T : Tup D a d n) :
    GL3Theta.applyAt0 D (minorPol D T) (U D (tor0 D cc δ) y G) ∈ Qbar ∧
    ‖cj Qbar ρ (GL3Theta.applyAt0 D (minorPol D T) (U D (tor0 D cc δ) y G))‖ ^ 2 ≤
      ((a.factorial : ℝ) ^ (∑ τ, n τ)) ^ 2 *
        (3 * (2 * ((fF D * a * d : ℕ) : ℝ) * D.host.rdE + 1) ^ (fF D * a * d) *
          normSq D (torConj D (tor0 D cc δ) Qbar ρ) (La D (torConj D (tor0 D cc δ) Qbar ρ) L L')
            (fnConj D Qbar ρ G) *
          (2 * Real.exp 1 * Real.pi * B / area (lamConj Qbar ρ (lamOf D cc δ))) ^ (a * ∑ τ, n τ)) := by sorry
