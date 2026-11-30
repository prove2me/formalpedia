-- Prove2me | Theorems.hex_d7.hex_4f.Thm_GlobalTheory_LocM_Lift_locToFrac_algebraMap
-- name    : GlobalTheory.LocM.Lift.locToFrac_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:43:56.258287+00:00
-- url     : https://prove2.me/theorems/d74f21c6-64b6-4212-866b-38ca685e4b30
-- title:
--   Lift: loc To Frac algebra Map
-- statement:
--   The Lift construction uses the loc To Frac algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocToFracAlgebraMap.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocToFracAlgebraMap.lean#L13-L15

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocToFracAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Lift
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.LocM.Lift.locToFrac_algebraMap (P : Ideal R) [P.IsPrime] (r : R) :
    locToFrac P (algebraMap R (Localization.AtPrime P) r) = algebraMap R (FractionRing R) r := by sorry
