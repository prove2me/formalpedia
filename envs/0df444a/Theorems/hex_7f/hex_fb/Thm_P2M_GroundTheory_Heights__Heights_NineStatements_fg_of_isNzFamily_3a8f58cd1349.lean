-- Prove2me | Theorems.hex_7f.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_fg_of_isNzFamily_3a8f58cd1349
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_fg_of_isNzFamily_3a8f58cd1349
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:27:29.882141+00:00
-- url     : https://prove2.me/theorems/7ffbe380-51df-4394-8a1e-d759b7738b37
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements fg of is Nz Family 3a8f58cd1349: P2 M Ground Theory Heights  Heights Nine Statements fg of is Nz Family 3a8f58cd1349
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements fg of is Nz Family 3a8f58cd1349 construction uses the P2 M Ground Theory Heights  Heights Nine Statements fg of is Nz Family 3a8f58cd1349 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PTorusIndex.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PTorusIndex.lean#L11-L32

import Mathlib
import Definitions.hex_21.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DifferentLatIndex
import Definitions.hex_5d.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PTorusIndex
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
open NumberField GroundTheory.Heights₂.Heights.LowerBoundFree

theorem P2M_GroundTheory_Heights__Heights_NineStatements_fg_of_isNzFamily_3a8f58cd1349 {Em : Type} [Field Em] [NumberField Em] {N : ℕ} {I : Submodule (𝓞 Em) (Fin N → Em)}
    {ρ : ℕ} {v : Fin ρ → Fin N → Em} (hv : IsNzFamily I ρ v) : I.FG := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«fg_of_isNzFamily» := P2M_GroundTheory_Heights__Heights_NineStatements_fg_of_isNzFamily_3a8f58cd1349
