-- Prove2me | Theorems.hex_65.hex_a4.Thm_GlobalTheory_SphEis_SphericalEisensteinCover_final_eq
-- name    : GlobalTheory.SphEis.SphericalEisensteinCover.final_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:14:19.832407+00:00
-- url     : https://prove2.me/theorems/65a42160-8d23-5906-9d6b-fd775a0dfff8
-- title:
--   Spherical Eisenstein Cover: final eq
-- statement:
--   The Spherical Eisenstein Cover construction uses the final eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicUnipotentRadicalCoveredByLeviConjugates.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicUnipotentRadicalCoveredByLeviConjugates.lean#L70-L78

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_a0.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFrameCoordsOfMemIsotropicUnipotenStatement
import Definitions.hex_2c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentRadicalPointWithCoordsStatement
import Definitions.hex_53.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinatesGroupLawStatement
import Definitions.hex_0a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRationalPointsOfUnipotentCoordsRationalStatement
import Definitions.hex_41.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompactOfUnipotentCoordinatesMemStatement
import Definitions.hex_1c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRectangularAdelicMatricesShrunkCompactStatement
import Definitions.hex_7e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverSkewHermitianAdelicMatricesShrunkCompactStatement
import Definitions.hex_a4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicUnipotentRadicalCoveredByLeviConjugates
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.SphericalEisensteinCover
variable {k A : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A] (s : A →+* A)
variable {j m : ℕ} (K : Matrix (Fin m) (Fin m) A)

theorem GlobalTheory.SphEis.SphericalEisensteinCover.final_eq (X y p : Matrix (Fin j) (Fin m) A) (c r z ws : Matrix (Fin j) (Fin j) A)
    (hR : c + X * (K * cT s (X + (y + p))) - (2⁻¹ : k) • (X * (K * cT s X)) + (2⁻¹ : k) • (y * (K * cT s y)) +
      (2⁻¹ : k) • (p * (K * cT s p)) + y * (K * cT s p) = r + (z + ws)) :
    (-((2⁻¹ : k) • (X * (K * cT s X))) - r) + c - (-X) * (K * cT s (X + (y + p))) =
      (z - (2⁻¹ : k) • (y * (K * cT s y))) + (ws - (2⁻¹ : k) • (p * (K * cT s p))) - y * (K * cT s p) := by sorry
