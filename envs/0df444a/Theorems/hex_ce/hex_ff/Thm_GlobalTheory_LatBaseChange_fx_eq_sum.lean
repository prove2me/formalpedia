-- Prove2me | Theorems.hex_ce.hex_ff.Thm_GlobalTheory_LatBaseChange_fx_eq_sum
-- name    : GlobalTheory.LatBaseChange.fx_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:56:03.59389+00:00
-- url     : https://prove2.me/theorems/ceff7c7f-5e37-5ee8-b241-559c14f2d9d0
-- title:
--   Lat Base Change: fx eq sum
-- statement:
--   The Lat Base Change construction uses the fx eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDescendsAlongFlatExtension.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDescendsAlongFlatExtension.lean#L27-L29

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ea.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDescendsAlongFlatExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct GlobalTheory.PerfdLat
open GlobalTheory GlobalTheory.LatBaseChange
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {f : A} {h : ℕ}
  {N : Submodule B (Fin h → B)} {L : Submodule A (Fin h → A)}
variable (hN : ∀ y : Fin h → B, algebraMap A B f • y ∈ N)
  (hL : ∀ x : Fin h → A, x ∈ L ↔ piMap (algebraMap A B) (Fin h) x ∈ N)
include hN hL

theorem GlobalTheory.LatBaseChange.fx_eq_sum (x : Fin h → A) : fx hN hL x = ∑ j, x j • fx hN hL (Pi.single j 1) := by sorry
