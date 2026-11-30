-- Prove2me | Theorems.hex_7a.hex_2b.Thm_LevelTowerAlt_exists_logNorms
-- name    : LevelTowerAlt.exists_logNorms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:30:18.33316+00:00
-- url     : https://prove2.me/theorems/7a2b1017-4e34-48e6-8c0a-de92120fcedf
-- title:
--   Level Tower Alt: exists log Norms
-- statement:
--   The Level Tower Alt construction uses the exists log Norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsCoordLattice.lean#L346-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsCoordLattice.lean#L346-L409

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_22.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RatProductFormulaStatement
import Definitions.hex_2a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsOfNonzeroAdelicStatement
import Definitions.hex_65.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ProductFormulaLogNormsStatement
import Definitions.hex_ff.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsExtDegreeAdelicStatement
import Definitions.hex_bf.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicLogIdealMaxElementStatement
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealMulSpanMapStatement
import Definitions.hex_9b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogIdealEqLogAbsNormStatement
import Definitions.hex_a6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFiniteStatement
import Definitions.hex_d3.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRingStatement
import Definitions.hex_02.hex_ef.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsCoordLattice
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GroundTheory.Heights₂.Heights

theorem LevelTowerAlt.exists_logNorms {L : Type} [Field L] [NumberField L] (B : HermitianBundle.{0} L)
    (F : Submodule (𝓞 L) B.carrier) {n : ℕ} (x : Fin n → B.carrier) (hx : ∀ i, x i ∈ F)
    (hli : LinearIndependent (𝓞 L) x) (hn : B.rank F = n) :
    ∃ N : Fl.LogNorms L, N.IsAdelic ∧ N.deg = B.normDegree F ∧ (∀ σ, N.inf σ = Real.log ‖B.gramDet σ x‖ / 2) ∧
      ∀ (p : Nat.Primes) (j : L →+* ℂ_[p]), ∃ (y : Fin n → B.carrier) (s : 𝓞 L) (T : Matrix (Fin n) (Fin n) (𝓞 L)),
        (∀ k, y k ∈ F) ∧ LinearIndependent (𝓞 L) y ∧
        (∀ z ∈ F, ∃ u : 𝓞 L, ‖j (u : L)‖ = 1 ∧ u • z ∈ Submodule.span (𝓞 L) (Set.range y)) ∧ ‖j (s : L)‖ = 1 ∧
        (∀ i, s • x i = ∑ k, T i k • y k) ∧ T.det ≠ 0 ∧ N.fin p j = Real.log ‖j ((T.det : 𝓞 L) : L)‖ := by sorry
