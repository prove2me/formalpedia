-- Prove2me | Theorems.hex_cd.hex_a1.Thm_GlobalTheory_DetShiftWeyl_eval_fullMinor
-- name    : GlobalTheory.DetShiftWeyl.eval_fullMinor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:41:08.869225+00:00
-- url     : https://prove2.me/theorems/cda16bf3-478d-588e-b199-9cb061693c2c
-- title:
--   Det Shift Weyl: eval full Minor
-- statement:
--   The Det Shift Weyl construction uses the eval full Minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetPowerProductMulMemDelWShiftIff.lean#L216-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetPowerProductMulMemDelWShiftIff.lean#L216-L223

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

theorem GlobalTheory.DetShiftWeyl.eval_fullMinor {K : Type} [CommRing K] (N : ℕ) (Y : Matrix (Fin N) (Fin N) K) :
    MvPolynomial.eval (fun k : Fin N × Fin N => Y k.1 k.2)
      (MvPolynomial.map (Int.castRingHom K) (lpMinor ℤ (r := N) (n := N) N le_rfl le_rfl)) = Y.det := by sorry
