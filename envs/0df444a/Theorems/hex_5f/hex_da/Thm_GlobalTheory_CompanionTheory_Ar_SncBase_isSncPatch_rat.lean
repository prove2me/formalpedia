-- Prove2me | Theorems.hex_5f.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_isSncPatch_rat
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.isSncPatch_rat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:51:39.019944+00:00
-- url     : https://prove2.me/theorems/5fda1254-6232-47b7-8030-465e80c8bd9c
-- title:
--   Snc Base: is Snc Patch rat
-- statement:
--   The Snc Base construction uses the is Snc Patch rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsSncPatchRat.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsSncPatchRat.lean#L29-L40

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.SncBase.isSncPatch_rat : IsSncPatch (Ω := ℚ) {⊤} ∅ 0 ⊤ Fin.elim0 0 := by sorry
