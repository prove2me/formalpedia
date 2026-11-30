-- Prove2me | Theorems.hex_75.hex_db.Thm_UpperTheory_V_LDataCardLeFinrank_classIff
-- name    : UpperTheory.V.LDataCardLeFinrank.classIff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:21:09.812327+00:00
-- url     : https://prove2.me/theorems/75dba4e9-1c95-5d3c-a3d5-21a228688f45
-- title:
--   LData Card Le Finrank: class Iff
-- statement:
--   The LData Card Le Finrank construction uses the class Iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/GaloisCohomologyLength/ClassIff.lean#L47-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/GaloisCohomologyLength/ClassIff.lean#L47-L75

import Mathlib
import Definitions.hex_2a.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_LevelInertiaLeLevelDec
import Definitions.hex_11.hex_ee.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAbelian
import Definitions.hex_c3.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ClassIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank

theorem UpperTheory.V.LDataCardLeFinrank.classIff :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (l : ℕ) [Fact l.Prime] (N : ℕ) [NeZero N] (g : Ω ≃+* Ω) (h : (ZMod N)ˣ), (∀ ζ : Ω, ζ ^ N = 1 → g ζ = ζ ^ (h : ZMod N).val) ↔
      ((∀ ζ : Ω, ζ ^ ordCompl[l] N = 1 → g ζ = ζ ^ ((ZMod.unitsMap (Nat.ordCompl_dvd N l) h : (ZMod (ordCompl[l] N))ˣ) : ZMod (ordCompl[l] N)).val) ∧
        ZMod.unitsMap (Nat.ordProj_dvd N l) h = KStar.TotallyRealRoots.redPow l (N.factorization l) (cyclotomicCharacter Ω l g)) := by sorry
