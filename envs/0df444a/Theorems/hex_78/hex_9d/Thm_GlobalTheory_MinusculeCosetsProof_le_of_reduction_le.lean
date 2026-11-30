-- Prove2me | Theorems.hex_78.hex_9d.Thm_GlobalTheory_MinusculeCosetsProof_le_of_reduction_le
-- name    : GlobalTheory.MinusculeCosetsProof.le_of_reduction_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:51:35.810792+00:00
-- url     : https://prove2.me/theorems/789df157-258f-5987-a319-cbc21dfc453b
-- title:
--   Minuscule Cosets Proof: le of reduction le
-- statement:
--   The Minuscule Cosets Proof construction uses the le of reduction le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L149-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L149-L164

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

theorem GlobalTheory.MinusculeCosetsProof.le_of_reduction_le {ϖ : O} (hm : ∀ x ∈ maximalIdeal O, ϖ ∣ x)
    {L L' : Submodule O (Fin n → F)} (h1 : L ≤ stdLattice O F n)
    (h2 : scaleBy O ϖ (stdLattice O F n) ≤ L') (h : reduction O L ≤ reduction O L') : L ≤ L' := by sorry
