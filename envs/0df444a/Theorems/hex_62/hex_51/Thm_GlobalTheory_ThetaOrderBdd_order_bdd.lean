-- Prove2me | Theorems.hex_62.hex_51.Thm_GlobalTheory_ThetaOrderBdd_order_bdd
-- name    : GlobalTheory.ThetaOrderBdd.order_bdd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:01:00.940671+00:00
-- url     : https://prove2.me/theorems/62519fab-7d8e-545c-93bf-f66e47a4e6e8
-- title:
--   Theta Order Bdd: order bdd
-- statement:
--   The Theta Order Bdd construction uses the order bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaOrderParameterSeriesBounded.lean#L112-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaOrderParameterSeriesBounded.lean#L112-L175

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
import Definitions.hex_f9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicComplexIntegralBoundedSeriesLaws
import Definitions.hex_5a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SqThD
import Definitions.hex_5c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslatePowerSeriesPowBoundedCoeffsOfTorsi
import Definitions.hex_16.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSigmaStarTranslatePowDecomposition
import Definitions.hex_48.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsAnalyticOfTendsto
import Definitions.hex_ff.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarCubeDerivWeierstrassPParameterSeriesBou
import Definitions.hex_21.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorCombinationParameterSeriesAlgebra
import Definitions.hex_09.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOrderParameterSeriesBounded
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open Filter
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.ThetaOrderBdd
open GlobalTheory.ThetaTransl GlobalTheory.ThetaTranslDecomp
variable {Λ : AddSubgroup ℂ}
set_option maxHeartbeats 800000

theorem GlobalTheory.ThetaOrderBdd.order_bdd : ∀ (p : ℕ) [Fact p.Prime] (g : GL3Theta.G1 p), g.Ok → IsLat g.abelian₂ → g2 g.abelian₂ ∈ Qbar →
    g3 g.abelian₂ ∈ Qbar → TaylorLogMetric.discr g.abelian₂ = 1 → AlgEnt (sgStar g.abelian₂) → ∀ v, v ∉ g.abelian₂ → wpF g.abelian₂ v ∈ Qbar →
    ∀ (k : ℕ) (G : ℂ → ℂ), AlgEnt G →
      (∀ ω ∈ g.abelian₂, ∀ z, G (z + ω) * sgStar g.abelian₂ z ^ k = G z * sgStar g.abelian₂ (z + ω) ^ k) →
      ∃ B : PowerSeries ℂ_[p], BddSer B ∧ g.atU G = ePhi1 g.lam g.abelian₂ g.C g.wq ^ k * B := by sorry
