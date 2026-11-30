-- Prove2me | Theorems.hex_c9.hex_f8.Thm_GlobalTheory_MinusculeCosetsProof_inclVec_injective
-- name    : GlobalTheory.MinusculeCosetsProof.inclVec_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:51:42.276344+00:00
-- url     : https://prove2.me/theorems/c9f87d58-8e04-56ef-8e79-a320a017deae
-- title:
--   Minuscule Cosets Proof: incl Vec injective
-- statement:
--   The Minuscule Cosets Proof construction uses the incl Vec injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L122-L126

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

theorem GlobalTheory.MinusculeCosetsProof.inclVec_injective (hinj : Function.Injective (algebraMap O F)) :
    Function.Injective (inclVec O F n) := by sorry
