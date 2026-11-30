-- Prove2me | Theorems.hex_53.hex_aa.Thm_GlobalTheory_DetShiftWeyl_delW_shift_le_map
-- name    : GlobalTheory.DetShiftWeyl.delW_shift_le_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:41:11.013944+00:00
-- url     : https://prove2.me/theorems/53aa41e0-3e96-5ecb-a463-964a8f794927
-- title:
--   Det Shift Weyl: del W shift le map
-- statement:
--   The Det Shift Weyl construction uses the del W shift le map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetPowerProductMulMemDelWShiftIff.lean#L265-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetPowerProductMulMemDelWShiftIff.lean#L265-L279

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

theorem GlobalTheory.DetShiftWeyl.delW_shift_le_map (p : ℕ) [Fact p.Prime] (T : Type) [Fintype T] (N : ℕ) (ν : T → Fin N → ℕ) (k : T → ℕ) :
    DelW p T N (fun τ r => ν τ r + k τ) ≤
      (DelW p T N ν ⊓ (polFunAdd ℂ_[p] T N).range).map (detMul ℂ_[p] N k) := by sorry
