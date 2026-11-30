-- Prove2me | Theorems.hex_7a.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_mul_adjugate_apply_eq_kMinor
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.mul_adjugate_apply_eq_kMinor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:45:58.334153+00:00
-- url     : https://prove2.me/theorems/7ab1dbee-bedb-4ad2-adc8-68f1d3274cda
-- title:
--   Cell: mul adjugate apply eq k Minor
-- statement:
--   The Cell construction uses the mul adjugate apply eq k Minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NormalizedMinorExtends.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NormalizedMinorExtends.lean#L15-L31

import Mathlib
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
import Definitions.hex_d6.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalizedMinorExtends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.mul_adjugate_apply_eq_kMinor {F : Type} [Field F] {n r : ℕ} (Y : Matrix (Fin n) (Fin r) F) (m : ℕ)
    (hm : m ≤ r) (J : Fin m → Fin n) (i : Fin n) (j : Fin m) :
    (Y.submatrix id (Fin.castLE hm) * (Y.submatrix J (Fin.castLE hm)).adjugate) i j =
      kMinor Y m hm (Function.update J j i) := by sorry
