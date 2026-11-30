-- Prove2me | Theorems.hex_8d.hex_d8.Thm_GlobalTheory_T_exists_fibreFieldPointsCardLE_of_isFinite_isAffine
-- name    : GlobalTheory.T.exists_fibreFieldPointsCardLE_of_isFinite_isAffine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:06.370408+00:00
-- url     : https://prove2.me/theorems/8dd80d56-9e26-5398-9cae-d16616a038a8
-- title:
--   T: exists fibre Field Points Card LE of is Finite is Affine
-- statement:
--   The T construction uses the exists fibre Field Points Card LE of is Finite is Affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFibreFieldPointsCardLEOfIsFiniteIsAffineStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFibreFieldPointsCardLEOfIsFiniteIsAffineStatement.lean#L7-L8

import Mathlib
import Definitions.hex_65.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFibreFieldPointsCardLEOfIsFiniteIsAffine
import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_95.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFibreFieldPointsCardLEOfIsFiniteIsAffineStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_fibreFieldPointsCardLE_of_isFinite_isAffine : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [IsAffine X], ∃ n, GlobalTheory.EtC.Tr.FibrePointsLE f n := by sorry
