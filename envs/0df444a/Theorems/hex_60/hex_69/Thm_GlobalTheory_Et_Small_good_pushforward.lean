-- Prove2me | Theorems.hex_60.hex_69.Thm_GlobalTheory_Et_Small_good_pushforward
-- name    : GlobalTheory.Et.Small.good_pushforward
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:48:38.327672+00:00
-- url     : https://prove2.me/theorems/6069058d-6afa-5e4b-a410-99e10421faeb
-- title:
--   Small: good pushforward
-- statement:
--   The Small construction uses the good pushforward property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L114-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L114-L126

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃

theorem GlobalTheory.Et.Small.good_pushforward {C : Type 1} [Category.{0} C] {D : Type 1} [Category.{0} D] (G : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [G.IsContinuous J K] [G.IsCocontinuous J K]
    (h : ∀ X : Dᵒᵖ, HasExactColimitsOfShape (CostructuredArrow G.op X) Ab.{1}) :
    Good (G.sheafPushforwardContinuous Ab.{1} J K) := by sorry
