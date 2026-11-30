-- Prove2me | Theorems.hex_d0.hex_3b.Thm_GlobalTheory_PrimeLabOrbit_frob_injective
-- name    : GlobalTheory.PrimeLabOrbit.frob_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:49:23.827524+00:00
-- url     : https://prove2.me/theorems/d03b0e67-4b14-4e2b-9f15-4edbd7e233a7
-- title:
--   Prime Lab Orbit: frob injective
-- statement:
--   The Prime Lab Orbit construction uses the frob injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonicIrreducibleInjectRegularCharacterOrbits.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonicIrreducibleInjectRegularCharacterOrbits.lean#L20-L26

import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_b1.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonicIrreducibleInjectRegularCharacterOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.PrimeLabOrbit
variable {g : ℕ} [hg : Fact g.Prime]

theorem GlobalTheory.PrimeLabOrbit.frob_injective {K : Type} [Field K] [Algebra (ZMod g) K] (n : ℕ) :
    Function.Injective (fun y : K => y ^ g ^ n) := by sorry
