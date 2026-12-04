-- Prove2me | Theorems.hex_48.hex_d0.Thm_GlobalTheory_ExpChoice_exists_dvr_notMem
-- name    : GlobalTheory.ExpChoice.exists_dvr_notMem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:25:08.236931+00:00
-- url     : https://prove2.me/theorems/48d074f6-f960-5722-9cda-0a369e908f75
-- title:
--   Exp Choice: exists dvr not Mem
-- statement:
--   The Exp Choice construction uses the exists dvr not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowerSectionSpecialFibre.lean#L123-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowerSectionSpecialFibre.lean#L123-L164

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

theorem GlobalTheory.ExpChoice.exists_dvr_notMem [IsLocallyNoetherian X]
    (hN : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (π : Γ(X, ⊤))
    (hπ : genericPoint X ∈ X.basicOpen π) {z₀ : X} (hz₀ : z₀ ∉ X.basicOpen π) :
    ∃ z : X, z ∉ X.basicOpen π ∧ IsDiscreteValuationRing (X.presheaf.stalk z) := by sorry
