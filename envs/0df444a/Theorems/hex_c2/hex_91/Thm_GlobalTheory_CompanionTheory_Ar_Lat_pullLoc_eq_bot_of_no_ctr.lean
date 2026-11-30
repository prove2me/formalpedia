-- Prove2me | Theorems.hex_c2.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Lat_pullLoc_eq_bot_of_no_ctr
-- name    : GlobalTheory.CompanionTheory.Ar.Lat.pullLoc_eq_bot_of_no_ctr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T12:01:29.972202+00:00
-- url     : https://prove2.me/theorems/c2913878-ce9d-4111-822a-2f25b2af3ead
-- title:
--   Lat: pull Loc eq bot of no ctr
-- statement:
--   The Lat construction uses the pull Loc eq bot of no ctr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GlueApplyOfNotInFibre.lean#L175-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GlueApplyOfNotInFibre.lean#L175-L177

import Mathlib
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_c3.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToToStalk
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory
variable {X X' X'' : Scheme.{0}} {Ω Ω' Ω'' : Type} [Field Ω] [Field Ω'] [Field Ω'']
  {E F : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup F] [Module Ω' F]
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'}
  {ξ'' : Spec (CommRingCat.of Ω'') ⟶ X''}

theorem GlobalTheory.CompanionTheory.Ar.Lat.pullLoc_eq_bot_of_no_ctr (L : Lat ξ E) {i : Ω →+* Ω'} (j : E →+ F) {p' : Cpt ξ'}
    (h : ∀ p : Cpt ξ, ¬ IsCtrOf i p p') : L.pullLoc ξ' i j p' = ⊥ := by sorry
