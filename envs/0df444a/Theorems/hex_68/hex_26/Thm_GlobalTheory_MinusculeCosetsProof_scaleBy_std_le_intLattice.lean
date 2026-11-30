-- Prove2me | Theorems.hex_68.hex_26.Thm_GlobalTheory_MinusculeCosetsProof_scaleBy_std_le_intLattice
-- name    : GlobalTheory.MinusculeCosetsProof.scaleBy_std_le_intLattice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:51:48.194257+00:00
-- url     : https://prove2.me/theorems/68267a96-127e-4b12-83b4-7b6a66956a18
-- title:
--   Minuscule Cosets Proof: scale By std le int Lattice
-- statement:
--   The Minuscule Cosets Proof construction uses the scale By std le int Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L70-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L70-L81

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

theorem GlobalTheory.MinusculeCosetsProof.scaleBy_std_le_intLattice {ϖ : O} {D D' : Matrix (Fin n) (Fin n) O}
    (h : D * D' = ϖ • (1 : Matrix (Fin n) (Fin n) O)) (k : GL (Fin n) O) :
    scaleBy O ϖ (stdLattice O F n) ≤ intLattice F ((k : Matrix (Fin n) (Fin n) O) * D) := by sorry
