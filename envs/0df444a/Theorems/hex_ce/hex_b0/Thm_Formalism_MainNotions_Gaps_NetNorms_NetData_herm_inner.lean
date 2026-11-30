-- Prove2me | Theorems.hex_ce.hex_b0.Thm_Formalism_MainNotions_Gaps_NetNorms_NetData_herm_inner
-- name    : Formalism.MainNotions.Gaps.NetNorms.NetData.herm_inner
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:59:35.891131+00:00
-- url     : https://prove2.me/theorems/ceb091c9-427e-56ae-bb6e-be82040a362e
-- title:
--   Net Data: herm inner
-- statement:
--   The Net Data construction uses the herm inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/InnerEuclideanEmbeddingEqAverage.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/InnerEuclideanEmbeddingEqAverage.lean#L37-L40

import Definitions.hex_fe.hex_e5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_NormEuclideanEmbeddingEqNetNorm
import Definitions.hex_f5.hex_06.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_InnerEuclideanEmbeddingEqAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module ComplexConjugate
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.NetNorms
variable {D : D7} {B : WeightFamilies.Prov D} {j : ℕ} {ka : WeightFamilies.Wt D j}
open Formalism.MainNotions.Gaps.NetNorms.NetData
variable (Nt : NetData B j ka)

theorem Formalism.MainNotions.Gaps.NetNorms.NetData.herm_inner (σ : B.KO →+* ℂ) (F G : B.Cusp j ka) :
    inner ℂ (Nt.herm.e σ F) (Nt.herm.e σ G) = inner ℂ (Nt.e0 σ F) (Nt.e0 σ G) := by sorry
