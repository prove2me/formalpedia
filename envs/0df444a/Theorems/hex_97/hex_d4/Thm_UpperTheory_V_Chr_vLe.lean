-- Prove2me | Theorems.hex_97.hex_d4.Thm_UpperTheory_V_Chr_vLe
-- name    : UpperTheory.V.Chr.vLe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:08:10.94352+00:00
-- url     : https://prove2.me/theorems/97d4339e-48de-54af-9049-31dd78fb2e9f
-- title:
--   Chr: v Le
-- statement:
--   The Chr construction uses the v Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/VLe.lean#L9-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/VLe.lean#L9-L60

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_29.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_SelFam
import Definitions.hex_6e.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LocUnr
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_b9.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_VLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr

theorem UpperTheory.V.Chr.vLe :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (N e n : ℕ) (ψ : G ℚ Ω →* Oˣ), N ≠ 0 → e ≠ 0 → n ≠ 0 → IsOpen (ψ.ker : Set (G ℚ Ω)) → ψ ^ n = 1 →
          V l e ψ ≤ V' l N e ψ + ((N.primeFactors.card * n.factorization l : ℕ) : ℕ∞) * eO l O ∧ (¬ l ∣ n → V l e ψ = V' l N e ψ) := by sorry
