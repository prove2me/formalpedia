-- Prove2me | Theorems.hex_d3.hex_64.Thm_GlobalTheory_CharFlag_stab_span
-- name    : GlobalTheory.CharFlag.stab_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:42:33.20489+00:00
-- url     : https://prove2.me/theorems/d36426b4-5a5d-5d0c-9b0c-30f7c8030277
-- title:
--   Char Flag: stab span
-- statement:
--   The Char Flag construction uses the stab span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStableCharacterFlagOfCharpolyFactor.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStableCharacterFlagOfCharpolyFactor.lean#L36-L41

import Mathlib
import Definitions.hex_aa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubRepApply
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CharFlag
variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]

theorem GlobalTheory.CharFlag.stab_span (π : Representation k Γ V) (x : V) (c : Γ → k) (hx : ∀ g, π g x = c g • x) :
    Stab π (Submodule.span k {x}) := by sorry
