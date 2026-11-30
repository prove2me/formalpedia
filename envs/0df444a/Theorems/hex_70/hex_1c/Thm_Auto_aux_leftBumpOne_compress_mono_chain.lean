-- Prove2me | Theorems.hex_70.hex_1c.Thm_Auto_aux_leftBumpOne_compress_mono_chain
-- name    : Auto.aux_leftBumpOne_compress_mono_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:13:42.371611+00:00
-- url     : https://prove2.me/theorems/701c8018-c5eb-55a5-b612-87bd4d0fd70e
-- title:
--   Auto: aux left Bump One compress mono chain
-- statement:
--   The Auto construction uses the aux left Bump One compress mono chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10601-L10672
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10601-L10672

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_leftBumpOne_compress_mono_chain
    (d : ℤ → ℤ → ℝ≥0∞) (hdiag : ∀ z, d z z = 0) :
    ∀ (J : ℕ) (t : Fin (J + 1) → ℤ), Monotone t →
      ∃ M : ℕ, M ≤ J ∧ ∃ q : Fin (M + 1) → ℤ,
        StrictMono q ∧ q 0 = t 0 ∧ q (Fin.last M) = t (Fin.last J) ∧
          aux_leftBumpOne_intEnergy d t = aux_leftBumpOne_intEnergy d q := by sorry
