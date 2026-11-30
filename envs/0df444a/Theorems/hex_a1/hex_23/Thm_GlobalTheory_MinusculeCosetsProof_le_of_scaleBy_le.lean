-- Prove2me | Theorems.hex_a1.hex_23.Thm_GlobalTheory_MinusculeCosetsProof_le_of_scaleBy_le
-- name    : GlobalTheory.MinusculeCosetsProof.le_of_scaleBy_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:51:38.177862+00:00
-- url     : https://prove2.me/theorems/a1231e52-3a4d-5100-9337-ab5047d8118f
-- title:
--   Minuscule Cosets Proof: le of scale By le
-- statement:
--   The Minuscule Cosets Proof construction uses the le of scale By le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L29-L38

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

theorem GlobalTheory.MinusculeCosetsProof.le_of_scaleBy_le {a : O} (ha : algebraMap O F a ≠ 0) {L L' : Submodule O (Fin n → F)}
    (h : scaleBy O a L ≤ scaleBy O a L') : L ≤ L' := by sorry
