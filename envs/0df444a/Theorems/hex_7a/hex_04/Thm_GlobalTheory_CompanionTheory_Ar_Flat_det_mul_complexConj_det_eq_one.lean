-- Prove2me | Theorems.hex_7a.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Flat_det_mul_complexConj_det_eq_one
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.det_mul_complexConj_det_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:46:27.130194+00:00
-- url     : https://prove2.me/theorems/7a041d93-92a5-5800-a811-5461c43c7e4d
-- title:
--   Flat: det mul complex Conj det eq one
-- statement:
--   The Flat construction uses the det mul complex Conj det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DetMulMapDetEqOneOfSesq.lean#L51-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DetMulMapDetEqOneOfSesq.lean#L51-L86

import Mathlib
import Definitions.hex_12.hex_60.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetMulMapDetEqOneOfSesq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.det_mul_complexConj_det_eq_one : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (V : Type) [AddCommGroup V] [Module E V] [Module ℚ V] [IsScalarTower ℚ E V] [FiniteDimensional E V] (B : LinearMap.BilinForm ℚ V), (∀ x, (∀ y, B x y = 0) → x = 0) → (∀ (a : E) x y, B (a • x) y = B x (IsCMField.complexConj E a • y)) → ∀ g : V →ₗ[E] V, (∀ x y, B (g x) (g y) = B x y) → LinearMap.det g * IsCMField.complexConj E (LinearMap.det g) = 1 := by sorry
