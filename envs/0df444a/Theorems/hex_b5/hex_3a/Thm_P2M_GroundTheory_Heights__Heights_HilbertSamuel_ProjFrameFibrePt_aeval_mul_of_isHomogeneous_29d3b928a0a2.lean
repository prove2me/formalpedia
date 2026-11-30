-- Prove2me | Theorems.hex_b5.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_mul_of_isHomogeneous_29d3b928a0a2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_mul_of_isHomogeneous_29d3b928a0a2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:23:37.979448+00:00
-- url     : https://prove2.me/theorems/b53abd20-8b35-5c90-8599-6a4fac17c427
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval mul of is Homogeneous 29d3b928a0a2: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval mul of is
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval mul of is Homogeneous 29d3b928a0a2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval mul of is Homogeneous 29d3b928a0a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameFibrePt.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameFibrePt.lean#L16-L22

import Mathlib
import Definitions.hex_ea.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameFibrePt
import Definitions.hex_50.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_POneBlockPointDeg
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_fe.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameFibrePt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_mul_of_isHomogeneous_29d3b928a0a2 {R J : Type*} [CommRing R] (c : J → R) (s : R) {f : MvPolynomial J ℤ}
    {n : ℕ} (hf : f.IsHomogeneous n) : aeval (fun i => c i * s) f = aeval c f * s ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFrameFibrePt».«aeval_mul_of_isHomogeneous» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_mul_of_isHomogeneous_29d3b928a0a2
