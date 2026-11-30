-- Prove2me | Theorems.hex_a6.hex_1b.Thm_GlobalTheory_MinusculeCosetsProof_reduction_intLattice
-- name    : GlobalTheory.MinusculeCosetsProof.reduction_intLattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:51:42.35345+00:00
-- url     : https://prove2.me/theorems/a61bb3de-9cd4-5ea3-bdaa-206974561b18
-- title:
--   Minuscule Cosets Proof: reduction int Lattice
-- statement:
--   The Minuscule Cosets Proof construction uses the reduction int Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L133-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L133-L147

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
variable [IsLocalRing O]

theorem GlobalTheory.MinusculeCosetsProof.reduction_intLattice (hinj : Function.Injective (algebraMap O F))
    (A : Matrix (Fin n) (Fin n) O) :
    reduction O (intLattice F A) = LinearMap.range (A.map (residue O)).mulVecLin := by sorry
