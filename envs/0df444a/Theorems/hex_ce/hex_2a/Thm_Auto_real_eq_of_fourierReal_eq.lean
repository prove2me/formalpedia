-- Prove2me | Theorems.hex_ce.hex_2a.Thm_Auto_real_eq_of_fourierReal_eq
-- name    : Auto.real_eq_of_fourierReal_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:47.796282+00:00
-- url     : https://prove2.me/theorems/ce2a0b0e-ef04-56a9-b3bb-abefd50d0229
-- title:
--   Auto: real eq of fourier Real eq
-- statement:
--   The Auto construction uses the real eq of fourier Real eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L79-L117
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L79-L117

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

theorem Auto.real_eq_of_fourierReal_eq (f g : ℝ → ℝ)
    (hf : MemW0 f) (hg : MemW0 g)
    (hfourierInt : Integrable (fun u => aux_fourierReal g u))
    (hfourier : ∀ u : ℝ, aux_fourierReal f u = aux_fourierReal g u) : f = g := by sorry
