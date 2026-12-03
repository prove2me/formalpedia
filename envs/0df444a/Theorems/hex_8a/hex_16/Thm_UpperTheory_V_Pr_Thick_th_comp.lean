-- Prove2me | Theorems.hex_8a.hex_16.Thm_UpperTheory_V_Pr_Thick_th_comp
-- name    : UpperTheory.V.Pr.Thick.th_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T21:01:54.333741+00:00
-- url     : https://prove2.me/theorems/8a16e2e9-fe2c-5602-9dae-ada3350f99ab
-- title:
--   Thick: th comp
-- statement:
--   The Thick construction uses the th comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ThickAlg.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ThickAlg.lean#L36-L38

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
variable {n : ℕ} {A Q G : Type} [CommRing A] [CommRing Q] [Group G]

theorem UpperTheory.V.Pr.Thick.th_comp {A' : Type} [CommRing A'] (e : A' →+* A) (f : A →+* Q) (σ : G →* Matrix (Fin n) (Fin n) Q)
    (y : MonoidAlgebra A' G) : th f σ (MonoidAlgebra.mapRingHom G e y) = th (f.comp e) σ y := by sorry
