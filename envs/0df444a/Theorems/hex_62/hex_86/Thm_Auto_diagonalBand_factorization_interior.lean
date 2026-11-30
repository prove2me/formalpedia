-- Prove2me | Theorems.hex_62.hex_86.Thm_Auto_diagonalBand_factorization_interior
-- name    : Auto.diagonalBand_factorization_interior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:53:45.78724+00:00
-- url     : https://prove2.me/theorems/62865007-803a-5d27-926e-c4ca02946801
-- title:
--   Auto: diagonal Band factorization interior
-- statement:
--   The Auto construction uses the diagonal Band factorization interior property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L411-L426
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L411-L426

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.diagonalBand_factorization_interior {n : ℕ} (hn : 2 < n)
    (D : ReductionData) (h : ℕ) (j : ℤ) :
    aux_diagonalBandKernel D.kernel D.a h j =
      fun v => ∫ p : ℝ,
        reductionNKernel n D h j (v.1 - p, v.2 - p) * reductionSigma D h j p := by sorry
