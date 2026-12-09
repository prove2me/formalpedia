-- Prove2me | Theorems.hex_c7.hex_ee.Thm_GlobalTheory_FlagZ_flDet_zero_last_isometric_triv
-- name    : GlobalTheory.FlagZ.flDet_zero_last_isometric_triv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T19:18:38.032355+00:00
-- url     : https://prove2.me/theorems/c7eef8e6-197c-50e4-a01d-109f50d1626d
-- title:
--   Flag Z: fl Det zero last isometric triv
-- statement:
--   The Flag Z construction uses the fl Det zero last isometric triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDeterminantEndpointsTrivial.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDeterminantEndpointsTrivial.lean#L14-L19

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLineShiftCoordinate
import Definitions.hex_6f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantEndpointsTrivial
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.Cartier
noncomputable section
open GlobalTheory GlobalTheory.FlagZ

theorem GlobalTheory.FlagZ.flDet_zero_last_isometric_triv : ∀ (ι : Type) [Fintype ι] (N : ℕ) (τ : ι),
    (flDet τ 0 : GlobalTheory.HermLB (flStr ι N)).Isometric (GlobalTheory.HermLB.triv _) ∧
      (flDet τ (Fin.last N) : GlobalTheory.HermLB (flStr ι N)).Isometric (GlobalTheory.HermLB.triv _) := by sorry
