-- Prove2me | Theorems.hex_b1.hex_a9.Thm_GlobalTheory_ExpChoice_exists_unit_mul_zpow
-- name    : GlobalTheory.ExpChoice.exists_unit_mul_zpow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:25:06.600391+00:00
-- url     : https://prove2.me/theorems/b1a98914-fe27-5834-80b5-068dd1c491b1
-- title:
--   Exp Choice: exists unit mul zpow
-- statement:
--   The Exp Choice construction uses the exists unit mul zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowerSectionSpecialFibre.lean#L27-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowerSectionSpecialFibre.lean#L27-L44

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_15.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowerSectionSpecialFibre
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ExpChoice
variable {X : Scheme.{0}} [IsIntegral X]
variable {z : X} [IsDiscreteValuationRing (X.presheaf.stalk z)]

theorem GlobalTheory.ExpChoice.exists_unit_mul_zpow {ϖ : X.presheaf.stalk z} (hϖ : Irreducible ϖ) {f : X.functionField}
    (hf : f ≠ 0) : ∃ (k : ℤ) (u : X.functionField), UnitAt z u ∧
      f = u * algebraMap _ X.functionField ϖ ^ k := by sorry
