-- Prove2me | Theorems.hex_50.hex_4b.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ann_eq_toAnn_13d114b44d68
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift__Ann_eq_toAnn_13d114b44d68
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:46:07.361431+00:00
-- url     : https://prove2.me/theorems/504bd292-ffe3-5af3-a290-eabcd84cc4c6
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift  Ann eq to Ann 13d114b44d68: P2 M Ground Theory PAdic Hodge Teich Lift  Ann eq to Ann 13d114b44d68
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift  Ann eq to Ann 13d114b44d68 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift  Ann eq to Ann 13d114b44d68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnnPt.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnnPt.lean#L21-L22

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}

theorem P2M_GroundTheory_PAdicHodge_TeichLift__Ann_eq_toAnn_13d114b44d68 (ξ : T.int) : T.ξAnn (ρ0 := ρ0) (σ0 := σ0) ξ = T.toAnn ρ0 σ0 (T.ξExt ξ ρ0) := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ξAnn_eq_toAnn» := P2M_GroundTheory_PAdicHodge_TeichLift__Ann_eq_toAnn_13d114b44d68
