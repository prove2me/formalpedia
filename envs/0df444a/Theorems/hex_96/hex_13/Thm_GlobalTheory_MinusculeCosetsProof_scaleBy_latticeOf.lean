-- Prove2me | Theorems.hex_96.hex_13.Thm_GlobalTheory_MinusculeCosetsProof_scaleBy_latticeOf
-- name    : GlobalTheory.MinusculeCosetsProof.scaleBy_latticeOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:51:53.899496+00:00
-- url     : https://prove2.me/theorems/9613fe43-440a-4a07-984c-17efb0ed49ee
-- title:
--   Minuscule Cosets Proof: scale By lattice Of
-- statement:
--   The Minuscule Cosets Proof construction uses the scale By lattice Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L40-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean#L40-L58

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

theorem GlobalTheory.MinusculeCosetsProof.scaleBy_latticeOf {a : O} {t : GL (Fin n) F} {D : Matrix (Fin n) (Fin n) O}
    (hD : a • (t : Matrix (Fin n) (Fin n) F) = D.map (algebraMap O F)) (k : GL (Fin n) O) :
    scaleBy O a (latticeOf O (Matrix.GeneralLinearGroup.map (algebraMap O F) k * t)) =
      intLattice F ((k : Matrix (Fin n) (Fin n) O) * D) := by sorry
