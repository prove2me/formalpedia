-- Prove2me | Theorems.hex_90.hex_b0.Thm_GlobalTheory_PlaceComp_StabLoc_mem_range_iff
-- name    : GlobalTheory.PlaceComp.StabLoc.mem_range_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:11:35.790153+00:00
-- url     : https://prove2.me/theorems/90b01be5-3ebb-55f5-8ca7-d591c4358c50
-- title:
--   Stab Loc: mem range iff
-- statement:
--   The Stab Loc construction uses the mem range iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StabilisesCompletedLatticeIffLocalMatrixIntegral.lean#L13-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StabilisesCompletedLatticeIffLocalMatrixIntegral.lean#L13-L46

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_09.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabilisesCompletedLatticeIffLocalMatrixIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.PlaceComp GlobalTheory.PlaceComp.StabLoc
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (O : Subring R)

theorem GlobalTheory.PlaceComp.StabLoc.mem_range_iff (m : GL n R) :
    m ∈ (Formalism.UG.bc (n := n) O.subtype).range ↔
      ∀ y : n → R, (∀ i, y i ∈ O) ↔ ∀ i, m.1.mulVec y i ∈ O := by sorry
