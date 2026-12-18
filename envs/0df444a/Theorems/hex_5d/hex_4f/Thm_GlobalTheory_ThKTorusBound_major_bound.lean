-- Prove2me | Theorems.hex_5d.hex_4f.Thm_GlobalTheory_ThKTorusBound_major_bound
-- name    : GlobalTheory.ThKTorusBound.major_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:16:11.526524+00:00
-- url     : https://prove2.me/theorems/5d4f6713-5b81-567b-b6ae-b266ab8de1c6
-- title:
--   Th KTorus Bound: major bound
-- statement:
--   The Th KTorus Bound construction uses the major bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvaluationCompactSetBound.lean#L257-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvaluationCompactSetBound.lean#L257-L311

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_12.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationGoodModelsIntertwine
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformSchwartzSeminormBound
import Definitions.hex_db.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPointwiseArchimedeanDecayBound
import Definitions.hex_1a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportDenom
import Definitions.hex_a7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatInvariantUnderIntegralLattice
import Definitions.hex_59.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSupportBoundedDenominators
import Definitions.hex_13.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharacterTrivialOnSmallIdeles
import Definitions.hex_a6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatLevelConductorCompatible
import Definitions.hex_b9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelsDifferBySymplecticMatrix
import Definitions.hex_d9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticChangeOfGoodModelsIntertwines
import Definitions.hex_e2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveSchwartzStatement
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairEvaluationSelfLinearStatement
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationCompactSetBound
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
open GlobalTheory.ThetaDenom
open GlobalTheory GlobalTheory.ThKTorusBound
open scoped Classical

theorem GlobalTheory.ThKTorusBound.major_bound : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' →
    ∀ (M₁ : Model σ X W) (e : Fn F n d →ₗ[ℂ] Fn F n d), M₁.IsGood B.ψ → IsEv B M M₁ 1 1 ∅ e →
    ∀ Cc : Set (UA σ X.J), IsCompact Cc → ∀ φ ∈ SB (Fin n × Fin d → Af F),
    ∀ N : ℕ, ∃ (C : ℝ) (k : ℕ), ∀ (f : SInf F (Fin n × Fin d)) (κ : UA σ X.J) (h : UA σ W.J), κ ∈ Cc →
      ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ C * (ht h : ℝ) ^ k ∧ ∀ z : Fin n × Fin d → AF F,
        ‖e (om (κ, h) (pureA F f φ)) z‖ ≤
          C * semK (Fin n × Fin d) k f * (ht h : ℝ) ^ k * ((1 + ∑ j, ∑ w : InfinitePlace F, mixedEmbedding.normAtPlace w (evI F (z j))) ^ N)⁻¹ ∧
        (e (om (κ, h) (pureA F f φ)) z ≠ 0 → ∀ j (v : Pl F), evFin F v ((m : AF F) * z j) ∈ v.adicCompletionIntegers F) := by sorry
