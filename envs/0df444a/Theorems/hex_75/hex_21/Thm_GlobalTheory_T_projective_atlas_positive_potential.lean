-- Prove2me | Theorems.hex_75.hex_21.Thm_GlobalTheory_T_projective_atlas_positive_potential
-- name    : GlobalTheory.T.projective_atlas_positive_potential
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:39:48.201391+00:00
-- url     : https://prove2.me/theorems/7521b799-ca58-5fc9-8d7a-2805f0773fc9
-- title:
--   T: projective atlas positive potential
-- statement:
--   The T construction uses the projective atlas positive potential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveAtlasPositivePotentialStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveAtlasPositivePotentialStatement.lean#L7-L8

import Mathlib
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotential
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_62.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotentialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.projective_atlas_positive_potential : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] (B : FinHolAtlas n Y), IsProjective B → ∃ Om : LocPot Y, IsPotential B Om ∧ IsPosPot B Om := by sorry
