-- Prove2me | Theorems.hex_50.hex_4a.Thm_GroundTheory_Automorphic_sub_hsTruncation_apply_basis
-- name    : GroundTheory.Automorphic.sub_hsTruncation_apply_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T23:35:50.849937+00:00
-- url     : https://prove2.me/theorems/504ab37e-336f-4868-b133-7dbbba0faea9
-- title:
--   Automorphic: sub hs Truncation apply basis
-- statement:
--   The Automorphic construction uses the sub hs Truncation apply basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HilbertSchmidtCompact.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HilbertSchmidtCompact.lean#L45-L52

import Mathlib
import Definitions.hex_73.hex_38.Def_GroundTheory_AutomorphicForms_HilbertSchmidt
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped ENNReal InnerProductSpace InnerProduct
open ContinuousLinearMap Filter Topology
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
omit [CompleteSpace H] [CompleteSpace K]

theorem GroundTheory.Automorphic.sub_hsTruncation_apply_basis {ι : Type*} [DecidableEq ι] (b : HilbertBasis ι 𝕜 H)
    (T : H →L[𝕜] K) (F : Finset ι) (j : ι) :
    (T - hsTruncation b T F) (b j) = if j ∈ F then 0 else T (b j) := by sorry
