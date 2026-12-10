-- Prove2me | Theorems.hex_b4.hex_ed.Thm_GlobalTheory_MomFin_moments_fin
-- name    : GlobalTheory.MomFin.moments_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:30:25.834607+00:00
-- url     : https://prove2.me/theorems/b4ed8df1-6bad-5f21-bfdf-aa53c54644ba
-- title:
--   Mom Fin: moments fin
-- statement:
--   The Mom Fin construction uses the moments fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitPeriodTranslatesMomentsFinite.lean#L77-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitPeriodTranslatesMomentsFinite.lean#L77-L176

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeTranslationOperatorEqPhaseMulNegComp
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_26.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LawsAndChart
import Definitions.hex_83.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentMeasureNormLeOneIffLatticeIntegralStatement
import Definitions.hex_7f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DiscOneScaleRatioIdealRingAlgebraicUnitStatement
import Definitions.hex_a1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFactsStatement
import Definitions.hex_ec.hex_78.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalizedVectorTranslatesPrimeOrderIntegralStatement
import Definitions.hex_a2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodLiftEqIdempotentLiftStatement
import Definitions.hex_84.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IteratedFDerivAlgebraicDirectionsJetTransportStatement
import Definitions.hex_2d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsPullbackStatement
import Definitions.hex_82.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAnalyticSetupPeriodLatticePairStatement
import Definitions.hex_7c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalizedThetaVectorIsometryIsThetaStatement
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicJetsOfAlgebraicTaylorStatement
import Definitions.hex_8a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PairingScaledDirectionsEqPeriodPairingStatement
import Definitions.hex_81.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicDirectionScaledEmbeddingStatement
import Definitions.hex_c9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodLiftsLatticeMapMemSetupGoodLiftsStatement
import Definitions.hex_ca.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimePowSmulGoodLiftMemSetupLatticeStatement
import Definitions.hex_4d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoefInWeilOperatorTranslateAlgebraicStatement
import Definitions.hex_6b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOnPadicIntOfEqOnNaturalsMomentStatement
import Definitions.hex_ae.hex_85.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitPeriodTranslatesMomentsFinite
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open GlobalTheory GlobalTheory.MomFin

theorem GlobalTheory.MomFin.moments_fin : (∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : IdE D → ℂ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → IsChi D χ → B.EqP χ) → (∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : IdE D → ℂ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → IsChi D χ → ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), admitted D N N' L L' → ∀ t : VC D N N', (∃ a : ℕ, 0 < a ∧ a • t ∈ La D B.tor L L') → ∀ α, taylor D (U D B.tor t (B.eNat χ N N' L L')) α ∈ Qbar) → (∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : IdE D → ℂ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → IsChi D χ → ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]), p ≠ 2 → jacobiSym (-(D.host.d : ℤ)) p = 1 → Nat.Coprime (Ideal.absNorm cc) p → ∃ Ω : ℂ_[p], ‖Ω‖ = 1 ∧ GlobalTheory.MomT.MomentsAt D cc δ (B.eNat χ) lam Ω) := by sorry
