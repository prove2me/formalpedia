-- Prove2me | Theorems.hex_ac.hex_7a.Thm_GlobalTheory_HerbrandLength_concl_subsingleton
-- name    : GlobalTheory.HerbrandLength.concl_subsingleton
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:56:44.597844+00:00
-- url     : https://prove2.me/theorems/ac7a9d01-8936-4788-80ae-dcbe976315a2
-- title:
--   Herbrand Length: concl subsingleton
-- statement:
--   The Herbrand Length construction uses the concl subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LengthCokerLsmulEqLengthKerAddSum.lean#L105-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LengthCokerLsmulEqLengthKerAddSum.lean#L105-L115

import Mathlib
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthEqKerAddRange
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthCokerLsmulEqLengthKerAddSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HerbrandLength
open IsLocalRing
variable {A : Type} [CommRing A]

theorem GlobalTheory.HerbrandLength.concl_subsingleton (b : A) (P : Finset (PrimeSpectrum A)) (M : Type) [AddCommGroup M]
    [Module A M] [Subsingleton M] : Concl b P M := by sorry
