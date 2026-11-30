-- Prove2me | Theorems.hex_d5.hex_b4.Thm_GlobalTheory_MinusculeCosetsProof_core
-- name    : GlobalTheory.MinusculeCosetsProof.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:54:37.937218+00:00
-- url     : https://prove2.me/theorems/d5b41456-03a6-58aa-8cea-839f20bab177
-- title:
--   Minuscule Cosets Proof: core
-- statement:
--   The Minuscule Cosets Proof construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L206-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L206-L241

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

theorem GlobalTheory.MinusculeCosetsProof.core (hinj : Function.Injective (algebraMap O F)) {ϖ : O}
    (hm : ∀ x ∈ maximalIdeal O, ϖ ∣ x) {a : O} (ha : algebraMap O F a ≠ 0)
    {t : GL (Fin n) F} {D D' : Matrix (Fin n) (Fin n) O}
    (hD : a • (t : Matrix (Fin n) (Fin n) F) = D.map (algebraMap O F))
    (h : D * D' = ϖ • (1 : Matrix (Fin n) (Fin n) O)) :
    (∀ g ∈ doubleCosetK O t, scaleBy O ϖ (stdLattice O F n) ≤ scaleBy O a (latticeOf O g) ∧
      scaleBy O a (latticeOf O g) ≤ stdLattice O F n) ∧
    Set.BijOn (fun c => reduction O (scaleBy O a (latticeOfCoset O c))) (cosetsIn O t)
      {U : Submodule (ResidueField O) (Fin n → ResidueField O) |
        Module.finrank (ResidueField O) U = (D.map (residue O)).rank} := by sorry
