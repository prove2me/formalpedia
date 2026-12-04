-- Prove2me | Theorems.hex_70.hex_18.Thm_GlobalTheory_ExpChoice_zpow_exponent_identity
-- name    : GlobalTheory.ExpChoice.zpow_exponent_identity
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:25:07.014238+00:00
-- url     : https://prove2.me/theorems/70185887-223f-5d1d-99a5-7159d7308cba
-- title:
--   Exp Choice: zpow exponent identity
-- statement:
--   The Exp Choice construction uses the zpow exponent identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowerSectionSpecialFibre.lean#L166-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowerSectionSpecialFibre.lean#L166-L170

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

theorem GlobalTheory.ExpChoice.zpow_exponent_identity {K : Type} [Field K] {p : K} (hp : p ≠ 0) (u v : K) (m t n : ℤ) (M : ℕ) :
    (u * p ^ m) ^ n * ((v * p ^ t) ^ M)⁻¹ = (u ^ n * (v ^ (M : ℤ))⁻¹) * p ^ (m * n - t * M) := by sorry
