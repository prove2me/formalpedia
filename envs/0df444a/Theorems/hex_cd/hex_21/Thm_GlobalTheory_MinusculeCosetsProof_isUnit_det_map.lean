-- Prove2me | Theorems.hex_cd.hex_21.Thm_GlobalTheory_MinusculeCosetsProof_isUnit_det_map
-- name    : GlobalTheory.MinusculeCosetsProof.isUnit_det_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:51:34.242667+00:00
-- url     : https://prove2.me/theorems/cd216313-8c3b-5400-a445-df6a5fd7d9fc
-- title:
--   Minuscule Cosets Proof: is Unit det map
-- statement:
--   The Minuscule Cosets Proof construction uses the is Unit det map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L166-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L166-L169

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

theorem GlobalTheory.MinusculeCosetsProof.isUnit_det_map (k : GL (Fin n) O) :
    IsUnit ((k : Matrix (Fin n) (Fin n) O).map (residue O)).det := by sorry
