-- Prove2me | Theorems.hex_c1.hex_30.Thm_GlobalTheory_DetShiftWeyl_detMul_apply
-- name    : GlobalTheory.DetShiftWeyl.detMul_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:41:13.167076+00:00
-- url     : https://prove2.me/theorems/c1307f3f-85a3-5e08-aacd-770458945868
-- title:
--   Det Shift Weyl: det Mul apply
-- statement:
--   The Det Shift Weyl construction uses the det Mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetPowerProductMulMemDelWShiftIff.lean#L235-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetPowerProductMulMemDelWShiftIff.lean#L235-L237

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetShiftWeyl
open MvPolynomial WeylLatticeDuality GlobalTheory.IntegralityCompare

theorem GlobalTheory.DetShiftWeyl.detMul_apply (K : Type) [CommRing K] {T : Type} [Fintype T] (N : ℕ) (k : T → ℕ)
    (F : (T → Matrix (Fin N) (Fin N) K) → K) (y : T → Matrix (Fin N) (Fin N) K) :
    detMul K N k F y = (∏ τ, (y τ).det ^ k τ) * F y := by sorry
