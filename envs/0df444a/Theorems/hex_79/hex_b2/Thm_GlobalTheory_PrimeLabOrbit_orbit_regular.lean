-- Prove2me | Theorems.hex_79.hex_b2.Thm_GlobalTheory_PrimeLabOrbit_orbit_regular
-- name    : GlobalTheory.PrimeLabOrbit.orbit_regular
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:53:19.411088+00:00
-- url     : https://prove2.me/theorems/79b28c5f-410e-5e29-a1f7-1d05050ed329
-- title:
--   Prime Lab Orbit: orbit regular
-- statement:
--   The Prime Lab Orbit construction uses the orbit regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonicIrreducibleInjectRegularCharacterOrbits.lean#L103-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonicIrreducibleInjectRegularCharacterOrbits.lean#L103-L123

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
variable {K : Type} [Field K] [Algebra (ZMod g) K]

theorem GlobalTheory.PrimeLabOrbit.orbit_regular {d : ℕ} {P : (ZMod g)[X]} (hP : IsPrimeLab d P) {u : K} (hu : aeval u P = 0) :
    ∀ i j, i < d → j < d → u ^ g ^ i = u ^ g ^ j → i = j := by sorry
