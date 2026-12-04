-- Prove2me | Theorems.hex_cf.hex_48.Thm_GlobalTheory_SpaceMove_move
-- name    : GlobalTheory.SpaceMove.move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:00:49.748669+00:00
-- url     : https://prove2.me/theorems/cf48aea3-73be-57f7-bea9-da4d186fb883
-- title:
--   Space Move: move
-- statement:
--   The Space Move construction uses the move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteBottomTripleTransportSameRanksConstants.lean#L265-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteBottomTripleTransportSameRanksConstants.lean#L265-L276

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

theorem GlobalTheory.SpaceMove.move {T : Type} {a a' d b b' k : ℕ} {G : Gm D a} {G' : Gm D a'} {H : Gm D d} (X : TriM T G G' H)
    (G₁ : Gm D b) (G₁' : Gm D b') (H₁ : Gm D k) (h1 : a = b) (h2 : a' = b') (h3 : d = k) (e1 : G₁ = 1) (e2 : G₁' = 1)
    (e3 : H₁ = 1) (s1 : X.rA.IsStd G) (s2 : X.rA'.IsStd G') (s3 : X.rW.IsStd H) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D)
    (α β : T → ((AE D)ˣ →* Circle)) (νH : T → Formalism.L2.Host.HChar D.host.E) (S : T → Finset (Formalism.L2.DIV.Pl D.host.E))
    (hX : X.Is ψ θ α β νH S) :
    ∃ X₁ : TriM T G₁ G₁' H₁, X₁.rA.IsStd G₁ ∧ X₁.rA'.IsStd G₁' ∧ X₁.rW.IsStd H₁ ∧ X₁.Is ψ θ α β νH S ∧
      ∀ c, X₁.IsConst ψ θ c → X.IsConst ψ θ c := by sorry
