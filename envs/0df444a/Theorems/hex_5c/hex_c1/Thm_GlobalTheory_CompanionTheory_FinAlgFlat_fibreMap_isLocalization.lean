-- Prove2me | Theorems.hex_5c.hex_c1.Thm_GlobalTheory_CompanionTheory_FinAlgFlat_fibreMap_isLocalization
-- name    : GlobalTheory.CompanionTheory.FinAlgFlat.fibreMap_isLocalization
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:30.655298+00:00
-- url     : https://prove2.me/theorems/5cc138b5-a184-52c8-b64e-b5694b2f18d5
-- title:
--   Fin Alg Flat: fibre Map is Localization
-- statement:
--   The Fin Alg Flat construction uses the fibre Map is Localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatOfFlatSpecialFibre.lean#L30-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatOfFlatSpecialFibre.lean#L30-L52

import Mathlib
import Definitions.hex_6a.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleFlatOfFlatAndFibreFlatStatement
import Definitions.hex_8c.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatOfFlatSpecialFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinAlgFlat

theorem GlobalTheory.CompanionTheory.FinAlgFlat.fibreMap_isLocalization (R k A B : Type*) [CommRing R] [CommRing k] [CommRing A]
    [CommRing B] [Algebra R k] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (M : Submonoid A) [IsLocalization M B] :
    letI := (fibreMap R k A B).toAlgebra
    IsLocalization (M.map (Algebra.TensorProduct.includeRight : A →ₐ[R] k ⊗[R] A))
      (k ⊗[R] B) := by sorry
