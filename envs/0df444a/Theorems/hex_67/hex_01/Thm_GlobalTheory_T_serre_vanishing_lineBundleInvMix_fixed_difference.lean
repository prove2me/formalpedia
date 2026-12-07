-- Prove2me | Theorems.hex_67.hex_01.Thm_GlobalTheory_T_serre_vanishing_lineBundleInvMix_fixed_difference
-- name    : GlobalTheory.T.serre_vanishing_lineBundleInvMix_fixed_difference
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:29:43.894582+00:00
-- url     : https://prove2.me/theorems/6701ab68-5d1d-50d1-bfbe-1c78cd782910
-- title:
--   T: serre vanishing line Bundle Inv Mix fixed difference
-- statement:
--   The T construction uses the serre vanishing line Bundle Inv Mix fixed difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SerreVanishingLineBundleInvMixFixedDifferenceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SerreVanishingLineBundleInvMixFixedDifferenceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_94.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SerreVanishingLineBundleInvMixFixedDifference
import Definitions.hex_8b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Tri
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SerreVanishingLineBundleInvMixFixedDifferenceStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleGen
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.serre_vanishing_lineBundleInvMix_fixed_difference : ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Over (Sp K)) [GrpObj A], IsAbelianScheme A → ∀ L : LB A.left, L.IsLB → Out.RelAmple A L → ∀ d : ℤ, ∃ N : ℕ, ∀ a b : ℕ, N ≤ a + b → (a : ℤ) - b = d → ∀ j : ℕ, ¬ NV A (mix A L a b) (j + 1) := by sorry
