-- Prove2me | Theorems.hex_cc.hex_f5.Thm_GlobalTheory_CompanionTheory_GL2Factorization_RealPlace_int_core
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.RealPlace.int_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:31:45.868904+00:00
-- url     : https://prove2.me/theorems/ccf53a85-240a-5609-8137-6ad876c7507b
-- title:
--   Real Place: int core
-- statement:
--   The Real Place construction uses the int core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealThetaIntegralConvergence.lean#L65-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealThetaIntegralConvergence.lean#L65-L85

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_5f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealWhittakerStatement
import Definitions.hex_88.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormRealWhittakerTorusLeStatement
import Definitions.hex_a7.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylTransposeInvIwasawaRealStatement
import Definitions.hex_c7.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbeddingIwasawaRealOrthogonalStatement
import Definitions.hex_d9.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Weyl3TransposeInvEmbeddingIwasawaStatement
import Definitions.hex_26.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfSmoothRealGL3Statement
import Definitions.hex_c0.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealEmbeddingGL3Statement
import Definitions.hex_f4.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealTransposeInvStatement
import Definitions.hex_fb.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousIwasawaRealParametrizationStatement
import Definitions.hex_59.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealRotationOrthogonalStatement
import Definitions.hex_7e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaRealOfDecayStatement
import Definitions.hex_9c.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZetaIntegrandDecayBoundStatement
import Definitions.hex_cd.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealThetaIntegralConvergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.RealPlace

theorem GlobalTheory.CompanionTheory.GL2Factorization.RealPlace.int_core (W₃ : GL (Fin 3) ℝ → ℂ) (W₂ : GL (Fin 2) ℝ → ℂ) (c3 : Continuous W₃) (c2 : Continuous W₂)
    (T : ℕ) (m : ℝ) (hm : 0 ≤ m)
    (h3 : ∀ N : ℕ, ∃ C : ℝ, ∀ (a b : ℝˣ) (k : GL (Fin 2) ℝ), k.val * k.valᵀ = 1 →
      ‖W₃ (GL2LocalData.emR (dg2 (a * b) b * k))‖ ≤
        C / (|(a : ℝ)| * |(b : ℝ)|) ^ T / ((1 + |(a : ℝ)|) * (1 + |(b : ℝ)|)) ^ N)
    (h2 : ∀ (a b : ℝˣ) (k : GL (Fin 2) ℝ), k.val * k.valᵀ = 1 → ‖W₂ (dg2 (a * b) b * k)‖ ≤ |(a : ℝ)| ^ m)
    (s : ℂ) (hs : (T : ℝ) + 3 < s.re) (ε : Bool) : Integrable (GL2LocalData.iwR W₃ W₂ s ε) GL2LocalData.mIwR := by sorry
