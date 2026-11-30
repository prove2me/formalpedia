-- Prove2me | Theorems.hex_5c.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MUcSmooth_smoothRepConj_smooth_of_da247b3854f8
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_MUcSmooth_smoothRepConj_smooth_of_da247b3854f8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:12:13.969607+00:00
-- url     : https://prove2.me/theorems/5c9a4ac0-ab98-5910-a75d-89ac9cd91b11
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements MUc Smooth smooth Rep Conj smooth of da247b3854f8: P2 M Ground Theory Heights  Heights Nine Statements MUc Smooth smooth Rep Conj smooth of da247b38
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements MUc Smooth smooth Rep Conj smooth of da247b3854f8 construction uses the P2 M Ground Theory Heights  Heights Nine Statements MUc Smooth smooth Rep Conj smooth of da247b3854f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PMUcSmooth.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PMUcSmooth.lean#L17-L23

import Mathlib
import Definitions.hex_9e.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcSmooth
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_8a.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.NineStatements.MUcSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_MUcSmooth_smoothRepConj_smooth_of_da247b3854f8 {P : Ideal (MRing ι)} {A Z : HermLine ι} (ha : Z.a = A.a) (hZ : IsSmoothHerm Z)
    (hh : ∀ z ∈ mcPts P, Z.h z = A.h z) : IsSmoothHerm (smoothRepConj P A) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«MUcSmooth».«smoothRepConj_smooth_of» := P2M_GroundTheory_Heights__Heights_NineStatements_MUcSmooth_smoothRepConj_smooth_of_da247b3854f8
