-- Prove2me | Theorems.hex_6a.hex_c3.Thm_GlobalTheory_GoodGenericInv_level_character_eq_of_eq
-- name    : GlobalTheory.GoodGenericInv.level_character_eq_of_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:56:08.052361+00:00
-- url     : https://prove2.me/theorems/6ac39a3c-a3ef-52b0-8687-a6f90bb00b38
-- title:
--   Good Generic Inv: level character eq of eq
-- statement:
--   The Good Generic Inv construction uses the level character eq of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GenericLevelCharacterAlternatingSignConjInv.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GenericLevelCharacterAlternatingSignConjInv.lean#L101-L104

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_4b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiIdemMulLvlIdemBaseNeZero
import Definitions.hex_2f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericLevelCharacterAlternatingSignConjInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField Matrix Formalism.DivisionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GoodGenericInv

theorem GlobalTheory.GoodGenericInv.level_character_eq_of_eq {E : Type} [Field E] [NumberField E] {Pg : Finset (Pl E)} {r : ℕ} {LL : Type} [CommRing LL]
    {L L' : LevelP Pg r LL} (h : L = L') (x : G0 Pg r) (hx : x ∈ L.H) (hx' : x ∈ L'.H) :
    L.chi ⟨x, hx⟩ = L'.chi ⟨x, hx'⟩ := by sorry
