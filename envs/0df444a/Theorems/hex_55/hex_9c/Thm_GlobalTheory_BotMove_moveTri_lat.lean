-- Prove2me | Theorems.hex_55.hex_9c.Thm_GlobalTheory_BotMove_moveTri_lat
-- name    : GlobalTheory.BotMove.moveTri_lat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:28:32.40346+00:00
-- url     : https://prove2.me/theorems/559c85d8-0016-5c67-998c-6d8863d644e7
-- title:
--   Bot Move: move Tri lat
-- statement:
--   The Bot Move construction uses the move Tri lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MoveTriLat.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MoveTriLat.lean#L40-L41

import Mathlib
import Definitions.hex_59.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitCharTriangle
import Definitions.hex_df.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoveTriLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BotMove
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle
variable {D : D7} {T : Type} {A A' WW : HSp D}
variable (Y : Tri T A A' WW) (ΛA : Submodule (𝓞 D.host.E) (Fin A.rank → D.host.E))
  (ΛA' : Submodule (𝓞 D.host.E) (Fin A'.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin WW.rank → D.host.E))
  (g : GA D A) (g' : GA D A') (h : GA D WW) (t₀ : T) (r r' : T → ℂ)

theorem GlobalTheory.BotMove.moveTri_lat : (moveTri Y ΛA ΛA' ΛW g g' h t₀ r r').rA.Λ = ΛA ∧ (moveTri Y ΛA ΛA' ΛW g g' h t₀ r r').rA'.Λ = ΛA' ∧
    (moveTri Y ΛA ΛA' ΛW g g' h t₀ r r').rW.Λ = ΛW := by sorry
