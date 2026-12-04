-- Prove2me | Theorems.hex_61.hex_a4.Thm_GlobalTheory_SpaceMove_is_iff
-- name    : GlobalTheory.SpaceMove.is_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:00:53.768502+00:00
-- url     : https://prove2.me/theorems/61a4c62d-b1a4-51dc-8d1c-aaca0a537b14
-- title:
--   Space Move: is iff
-- statement:
--   The Space Move construction uses the is iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteBottomTripleTransportSameRanksConstants.lean#L255-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteBottomTripleTransportSameRanksConstants.lean#L255-L263

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_a0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleTransportSameRanksConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SpaceMove
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle Matrix
open scoped TensorProduct
variable {D : D7}

theorem GlobalTheory.SpaceMove.is_iff {T : Type} {A A' WW : HSp D} (X : Tri T A A' WW) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D)
    (α β : T → ((AE D)ˣ →* Circle)) (νH : T → Formalism.L2.Host.HChar D.host.E) (S : T → Finset (Formalism.L2.DIV.Pl D.host.E)) :
    X.Is ψ θ α β νH S ↔ (triTo X).Is ψ θ α β νH S := by sorry
