-- Prove2me | Theorems.hex_b8.hex_43.Thm_GlobalTheory_RayNatGalois_isGalois_of_isRay_nat
-- name    : GlobalTheory.RayNatGalois.isGalois_of_isRay_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T22:51:25.454583+00:00
-- url     : https://prove2.me/theorems/b8432b56-1d3b-5923-9232-eab771ea8d72
-- title:
--   Ray Nat Galois: is Galois of is Ray nat
-- statement:
--   The Ray Nat Galois construction uses the is Galois of is Ray nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsGaloisRatComplexImageRayClassField.lean#L68-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsGaloisRatComplexImageRayClassField.lean#L68-L84

import Mathlib
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_ba.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsGaloisOfIsRayFieldTop
import Definitions.hex_77.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaloisRatComplexImageRayClassField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.Published GlobalTheory.RayTopGalois GlobalTheory.FieldSize
open GlobalTheory GlobalTheory.RayNatGalois

theorem GlobalTheory.RayNatGalois.isGalois_of_isRay_nat (K : Type) {L N : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field N]
    [NumberField N] [Algebra K L] [Algebra L N] [Algebra K N] [IsScalarTower K L N] [IsGalois K L]
    [IsAbelianGalois L N] {n : ℕ} (hn : n ≠ 0) (h : IsRay N (Ideal.span {(n : 𝓞 L)})) : IsGalois K N := by sorry
