-- Prove2me | Theorems.hex_aa.hex_3e.Thm_GlobalTheory_TypeSum_CasBasisFacts_casimir_unit_skew_diff_hs_le_one
-- name    : GlobalTheory.TypeSum.CasBasisFacts.casimir_unit_skew_diff_hs_le_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:51:51.510544+00:00
-- url     : https://prove2.me/theorems/aa3e5dd4-e3d4-5df5-a10b-4a05441f9406
-- title:
--   Cas Basis Facts: casimir unit skew diff hs le one
-- statement:
--   The Cas Basis Facts construction uses the casimir unit skew diff hs le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IndefiniteUnitaryLieOrthonormalBasesProps.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IndefiniteUnitaryLieOrthonormalBasesProps.lean#L110-L114

import Mathlib
import Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InvSqrtTwo
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IndefiniteUnitaryLieOrthonormalBasesProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasisFacts
variable {n : ℕ}

theorem GlobalTheory.TypeSum.CasBasisFacts.casimir_unit_skew_diff_hs_le_one (a b : Fin n) (hab : a ≠ b) : hs (invSqrtTwo • (unitE a b - unitE b a)) ≤ 1 := by sorry
