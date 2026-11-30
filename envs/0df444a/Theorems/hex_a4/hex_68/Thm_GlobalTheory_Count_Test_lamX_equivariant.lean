-- Prove2me | Theorems.hex_a4.hex_68.Thm_GlobalTheory_Count_Test_lamX_equivariant
-- name    : GlobalTheory.Count.Test.lamX_equivariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:35:20.659126+00:00
-- url     : https://prove2.me/theorems/a4688e22-2789-57ef-8382-12e321b041f5
-- title:
--   Test: lam X equivariant
-- statement:
--   The Test construction uses the lam X equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/LamXEquivariant.lean#L80-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/LamXEquivariant.lean#L80-L94

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Test
open Formalism.MainNotions.S GlobalTheory.Count
variable (I : AutInst)

theorem GlobalTheory.Count.Test.lamX_equivariant (g x : I.GA) (γ : GL (Fin I.n) I.E)
    (h : I.fmat g.2 = (γ : Matrix (Fin I.n) (Fin I.n) I.E).map (Formalism.UG.inclE (F := I.F) (Af I.F)))
    (y : Fin I.n → I.E) :
    (γ : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ y ∈ lamX I (g * x) ↔ y ∈ lamX I x := by sorry
