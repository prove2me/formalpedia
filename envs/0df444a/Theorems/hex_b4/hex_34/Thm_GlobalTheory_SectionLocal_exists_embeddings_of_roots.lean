-- Prove2me | Theorems.hex_b4.hex_34.Thm_GlobalTheory_SectionLocal_exists_embeddings_of_roots
-- name    : GlobalTheory.SectionLocal.exists_embeddings_of_roots
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:31:31.454849+00:00
-- url     : https://prove2.me/theorems/b4346e0f-103a-5295-8117-78f87dc698e0
-- title:
--   Section Local: exists embeddings of roots
-- statement:
--   The Section Local construction uses the exists embeddings of roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsContinuousOnEmbeddings.lean#L78-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsContinuousOnEmbeddings.lean#L78-L107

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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open Polynomial

theorem GlobalTheory.SectionLocal.exists_embeddings_of_roots {F L : Type} [Field F] [Field L] [Algebra F L]
    (pb : PowerBasis F L) (τ : F →+* ℂ) {n : ℕ} (r : Fin n → ℂ)
    (hr : ∀ z, ((minpoly F pb.gen).map τ).eval z = 0 ↔ ∃ i, r i = z) :
    ∃ P : Fin n → (L →+* ℂ), (∀ k, P k pb.gen = r k) ∧
      Set.range P = {P : L →+* ℂ | P.comp (algebraMap F L) = τ} := by sorry
