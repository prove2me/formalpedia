-- Prove2me | Theorems.hex_a2.hex_69.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JQExpansion_periodic_comp_ofComplex_of_9ddb0cf41f2e
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JQExpansion_periodic_comp_ofComplex_of_9ddb0cf41f2e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:24.258249+00:00
-- url     : https://prove2.me/theorems/a2690b84-c35d-5440-9a35-785ddaefb50a
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg JQExpansion periodic comp of Complex of 9ddb0cf41f2e: P2 M Ground Theory Heights  Heights Chowla Selberg JQExpansion periodic comp of Complex of 9ddb
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg JQExpansion periodic comp of Complex of 9ddb0cf41f2e construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg JQExpansion periodic comp of Complex of 9ddb0cf41f2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PJQExpansion.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PJQExpansion.lean#L16-L24

import Mathlib
import Definitions.hex_20.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_JQExpansion
import Definitions.hex_3b.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_DeltaQExpansionIntegral
import Definitions.hex_50.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantSurjective
import Definitions.hex_99.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PJQExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm EisensteinSeries PowerSeries GroundTheory.Global.Elliptic Function
open scoped MatrixGroups Manifold
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.JQExpansion

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JQExpansion_periodic_comp_ofComplex_of_9ddb0cf41f2e {f : ℍ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → f (ofComplex (z + 1)) = f (ofComplex z)) :
    Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«JQExpansion».«periodic_comp_ofComplex_of» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JQExpansion_periodic_comp_ofComplex_of_9ddb0cf41f2e
