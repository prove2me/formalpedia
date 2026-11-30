-- Prove2me | Theorems.hex_57.hex_4e.Thm_P2M_GlobalTheory_DetShiftWeyl_rowDiv_smul__da60145accdd
-- name    : P2M_GlobalTheory_DetShiftWeyl_rowDiv_smul__da60145accdd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:41:11.170326+00:00
-- url     : https://prove2.me/theorems/574e28ff-3e04-5e39-af42-2f6edc805b24
-- title:
--   P2 M Global Theory Det Shift Weyl row Div smul  da60145accdd: P2 M Global Theory Det Shift Weyl row Div smul  da60145accdd
-- statement:
--   The P2 M Global Theory Det Shift Weyl row Div smul  da60145accdd construction uses the P2 M Global Theory Det Shift Weyl row Div smul  da60145accdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetPowerProductMulMemDelWShiftIff.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetPowerProductMulMemDelWShiftIff.lean#L97-L100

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

theorem P2M_GlobalTheory_DetShiftWeyl_rowDiv_smul__da60145accdd (R : Type) [CommRing R] {r n : ℕ} (a b : Fin r) (k : ℕ) (t : R)
    (f : MvPolynomial (Fin r × Fin n) R) : rowDiv R a b k (t • f) = t • rowDiv R a b k f := by sorry

alias «GlobalTheory».«DetShiftWeyl».«rowDiv_smul'» := P2M_GlobalTheory_DetShiftWeyl_rowDiv_smul__da60145accdd
