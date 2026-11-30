-- Prove2me | Theorems.hex_81.hex_3c.Thm_GlobalTheory_MinusculeCosetsProof_exists_lift
-- name    : GlobalTheory.MinusculeCosetsProof.exists_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:51:51.894119+00:00
-- url     : https://prove2.me/theorems/813c144a-a133-4705-97c5-ed0c6bd0b655
-- title:
--   Minuscule Cosets Proof: exists lift
-- statement:
--   The Minuscule Cosets Proof construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L171-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L171-L181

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

theorem GlobalTheory.MinusculeCosetsProof.exists_lift (M : Matrix (Fin n) (Fin n) (ResidueField O)) (hM : IsUnit M.det) :
    ∃ k : GL (Fin n) O, (k : Matrix (Fin n) (Fin n) O).map (residue O) = M := by sorry
