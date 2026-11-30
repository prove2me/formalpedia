-- Prove2me | Theorems.hex_52.hex_68.Thm_GlobalTheory_MinusculeCosetsProof_intLattice_le_std
-- name    : GlobalTheory.MinusculeCosetsProof.intLattice_le_std
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:51:28.919699+00:00
-- url     : https://prove2.me/theorems/52680c2a-b874-5698-809c-fb68888ad64d
-- title:
--   Minuscule Cosets Proof: int Lattice le std
-- statement:
--   The Minuscule Cosets Proof construction uses the int Lattice le std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L66-L68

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

theorem GlobalTheory.MinusculeCosetsProof.intLattice_le_std (A : Matrix (Fin n) (Fin n) O) : intLattice F A ≤ stdLattice O F n := by sorry
