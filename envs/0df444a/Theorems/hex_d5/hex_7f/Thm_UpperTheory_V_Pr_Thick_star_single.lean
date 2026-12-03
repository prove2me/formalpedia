-- Prove2me | Theorems.hex_d5.hex_7f.Thm_UpperTheory_V_Pr_Thick_star_single
-- name    : UpperTheory.V.Pr.Thick.star_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T21:01:54.750704+00:00
-- url     : https://prove2.me/theorems/d57f3e24-2c6a-5434-bb32-a86a5fee0efd
-- title:
--   Thick: star single
-- statement:
--   The Thick construction uses the star single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ThickAlg.lean#L467-L471
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ThickAlg.lean#L467-L471

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr UpperTheory.V.Pr.Thick

theorem UpperTheory.V.Pr.Thick.star_single {l : ℕ} [Fact l.Prime] (G : GFrame l) (O : Type) [CommRing O] [Algebra ℤ_[l] O] (R : Type)
    [CommRing R] [Algebra O R] (n : ℕ) (g : G.G₀) (a : R) :
    G.star O R n (MonoidAlgebra.single g a) =
      MonoidAlgebra.single (G.conj g)⁻¹ (a * ((G.eps O R g ^ (1 - (n : ℤ)) : Rˣ) : R)) := by sorry
