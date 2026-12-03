-- Prove2me | Theorems.hex_a0.hex_32.Thm_GlobalTheory_PlaceDiv_single_mem
-- name    : GlobalTheory.PlaceDiv.single_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:01:47.081401+00:00
-- url     : https://prove2.me/theorems/a032ef8d-4737-5fd4-bbd2-df12b809c995
-- title:
--   Place Div: single mem
-- statement:
--   The Place Div construction uses the single mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalMatrixDoubleCosetOfElementaryDivisors.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalMatrixDoubleCosetOfElementaryDivisors.lean#L14-L17

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_c4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralFiniteAdelesTensorIffLocalOrders
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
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
open GlobalTheory GlobalTheory.PlaceDiv
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (O : Subring R)

theorem GlobalTheory.PlaceDiv.single_mem (j i : n) : (Pi.single j (1 : R) : n → R) i ∈ O := by sorry
