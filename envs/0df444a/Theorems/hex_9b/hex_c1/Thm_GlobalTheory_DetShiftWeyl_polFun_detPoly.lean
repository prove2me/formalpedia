-- Prove2me | Theorems.hex_9b.hex_c1.Thm_GlobalTheory_DetShiftWeyl_polFun_detPoly
-- name    : GlobalTheory.DetShiftWeyl.polFun_detPoly
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:41:12.670786+00:00
-- url     : https://prove2.me/theorems/9bc1a2b0-53ca-51c8-bed6-0daa24ba04dd
-- title:
--   Det Shift Weyl: pol Fun det Poly
-- statement:
--   The Det Shift Weyl construction uses the pol Fun det Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetPowerProductMulMemDelWShiftIff.lean#L284-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetPowerProductMulMemDelWShiftIff.lean#L284-L292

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

theorem GlobalTheory.DetShiftWeyl.polFun_detPoly (K : Type) [CommRing K] {T : Type} [Fintype T] (N : ℕ) (k : T → ℕ)
    (y : T → Matrix (Fin N) (Fin N) K) : polFun (detPoly K N k) y = ∏ τ, (y τ).det ^ k τ := by sorry
