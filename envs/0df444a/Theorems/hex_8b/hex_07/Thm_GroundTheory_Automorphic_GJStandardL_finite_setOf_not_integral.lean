-- Prove2me | Theorems.hex_8b.hex_07.Thm_GroundTheory_Automorphic_GJStandardL_finite_setOf_not_integral
-- name    : GroundTheory.Automorphic.GJStandardL.finite_setOf_not_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T22:54:41.691102+00:00
-- url     : https://prove2.me/theorems/8b071829-09e8-5ecd-acdc-54e44b839009
-- title:
--   GJStandard L: finite set Of not integral
-- statement:
--   The GJStandard L construction uses the finite set Of not integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLTensor.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLTensor.lean#L45-L52

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJStandardL.finite_setOf_not_integral (y : Fin n × Fin n → FiniteAdeleRing (𝓞 K) K) :
    {v : HeightOneSpectrum (𝓞 K) | ∃ ij, y ij v ∉ v.adicCompletionIntegers K}.Finite := by sorry
