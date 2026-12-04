-- Prove2me | Theorems.hex_bd.hex_32.Thm_P2M_GlobalTheory_Katz_WittHaus_constantCoeff_subst_of_zero__a9eddd8ac3e9
-- name    : P2M_GlobalTheory_Katz_WittHaus_constantCoeff_subst_of_zero__a9eddd8ac3e9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:49.163327+00:00
-- url     : https://prove2.me/theorems/bd32a2b7-ee7c-50a0-8715-4e28fe6df1cf
-- title:
--   P2 M Global Theory Katz Witt Haus constant Coeff subst of zero  a9eddd8ac3e9: P2 M Global Theory Katz Witt Haus constant Coeff subst of zero  a9eddd8ac3e9
-- statement:
--   The P2 M Global Theory Katz Witt Haus constant Coeff subst of zero  a9eddd8ac3e9 construction uses the P2 M Global Theory Katz Witt Haus constant Coeff subst of zero  a9eddd8ac3e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffSubstOfZero.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffSubstOfZero.lean#L12-L20

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstOfZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.WittHaus

theorem P2M_GlobalTheory_Katz_WittHaus_constantCoeff_subst_of_zero__a9eddd8ac3e9 {σ τ R : Type} [CommRing R] {a : σ → MvPowerSeries τ R}
    (ha : HasSubst a) (ha' : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by sorry

alias «GlobalTheory».«Katz».«WittHaus».«constantCoeff_subst_of_zero'» := P2M_GlobalTheory_Katz_WittHaus_constantCoeff_subst_of_zero__a9eddd8ac3e9
