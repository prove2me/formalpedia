-- Prove2me | Theorems.hex_88.hex_e6.Thm_UpperTheory_residual_ok_of_local_chars_restrict
-- name    : UpperTheory.residual_ok_of_local_chars_restrict
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:52:27.797913+00:00
-- url     : https://prove2.me/theorems/88e6363c-b111-5981-91cd-5317e3a1acc3
-- title:
--   Upper Theory: residual ok of local chars restrict
-- statement:
--   The Upper Theory construction uses the residual ok of local chars restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ResidualOkOfLocalCharsRestrict.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ResidualOkOfLocalCharsRestrict.lean#L56-L66

import Definitions.hex_a3.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CrDefs
import Definitions.hex_0f.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ResidualDatumInertiaCharactersTrivial
import Definitions.hex_e3.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ResidualOkOfLocalCharsRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Alg UpperTheory.V.Pr UpperTheory.V

theorem UpperTheory.residual_ok_of_local_chars_restrict :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] [CharP (ResidueField O) l]
      {G : W.GFrame l} {n : ℕ} (r : W.Resid G O n), 1 ≤ n →
      (∀ v i g, r.psib v i g = r.chib i (G.φ v g)) → r.Ok := by sorry
