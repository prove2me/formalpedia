-- Prove2me | Theorems.hex_76.hex_f4.Thm_GlobalTheory_SectionLocal_exists_continuousOn_embeddings
-- name    : GlobalTheory.SectionLocal.exists_continuousOn_embeddings
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:31:34.45926+00:00
-- url     : https://prove2.me/theorems/76f4b869-9f6f-547f-9657-ce01a8a8012e
-- title:
--   Section Local: exists continuous On embeddings
-- statement:
--   The Section Local construction uses the exists continuous On embeddings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsContinuousOnEmbeddings.lean#L109-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsContinuousOnEmbeddings.lean#L109-L210

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_c4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsLinearIndependentDIffTrdegAdjoinEq
import Definitions.hex_63.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AeEvalCircleMapNeZero
import Definitions.hex_38.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AemeasurableFinsumSection
import Definitions.hex_1b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AlgebraicCurves_AlgebraicIndependentFreeVar
import Definitions.hex_1e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IntegralAndRationalOfPolynomialGrowth
import Definitions.hex_52.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ContDiffEvalFun
import Definitions.hex_49.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsContinuousOnEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.SectionLocal
open Filter Topology

theorem GlobalTheory.SectionLocal.exists_continuousOn_embeddings (K : Type) [Field K] [CharZero K] (σ : Type) (L : Type)
    [Field L] [Algebra (FractionRing (MvPolynomial σ K)) L]
    [FiniteDimensional (FractionRing (MvPolynomial σ K)) L] (sg : K →+* ℂ)
    (G : Set (σ → ℂ))
    (hG : ∀ t ∈ G, ∀ p : MvPolynomial σ K, p ≠ 0 → MvPolynomial.eval₂ sg t p ≠ 0)
    (t₀ : σ → ℂ) (ht₀ : t₀ ∈ G) :
    ∃ U ∈ 𝓝 t₀, ∃ (n : ℕ) (Q : Fin n → (σ → ℂ) → (L →+* ℂ)),
      (∀ k a, ContinuousOn (fun t => Q k t a) (U ∩ G)) ∧
      ∀ t ∈ U ∩ G, Function.Injective (fun k => Q k t) ∧
        Set.range (fun k => Q k t) = {P : L →+* ℂ | ∀ p : MvPolynomial σ K,
          P (algebraMap (FractionRing (MvPolynomial σ K)) L
            (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p)) =
            MvPolynomial.eval₂ sg t p} := by sorry
