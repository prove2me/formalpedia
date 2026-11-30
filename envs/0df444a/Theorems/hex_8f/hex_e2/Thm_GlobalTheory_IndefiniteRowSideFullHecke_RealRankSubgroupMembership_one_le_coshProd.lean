-- Prove2me | Theorems.hex_8f.hex_e2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealRankSubgroupMembership_one_le_coshProd
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership.one_le_coshProd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:14:27.807125+00:00
-- url     : https://prove2.me/theorems/8fe2e6ec-beff-542b-8d27-8d29df291cbb
-- title:
--   Real Rank Subgroup Membership: one le cosh Prod
-- statement:
--   The Real Rank Subgroup Membership construction uses the one le cosh Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/SingularValueFrame.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/SingularValueFrame.lean#L38-L40

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
variable {n : ℕ} (ε : Fin n → Bool)

theorem GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership.one_le_coshProd (X : Matrix (Fin n) (Fin n) ℂ) : 1 ≤ coshProd ε X := by sorry
