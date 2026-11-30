-- Prove2me | Theorems.hex_c0.hex_e4.Thm_GlobalTheory_MinusculeCosetsProof_mem_scaleBy
-- name    : GlobalTheory.MinusculeCosetsProof.mem_scaleBy
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:21:57.627701+00:00
-- url     : https://prove2.me/theorems/c0e4fbb2-c0e0-42e3-8f6e-dd74b72c1f29
-- title:
--   Minuscule Cosets Proof: mem scale By
-- statement:
--   The Minuscule Cosets Proof construction uses the mem scale By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L26-L27

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinusculeCosetsProof
open Matrix IsLocalRing GlobalTheory.IndefiniteRowSideFullHecke.LatticeCosetUniformizer
variable {O F : Type} [CommRing O] [Field F] [Algebra O F] {n : ℕ}

theorem GlobalTheory.MinusculeCosetsProof.mem_scaleBy (a : O) (L : Submodule O (Fin n → F)) (x : Fin n → F) :
    x ∈ scaleBy O a L ↔ ∃ y ∈ L, a • y = x := by sorry
