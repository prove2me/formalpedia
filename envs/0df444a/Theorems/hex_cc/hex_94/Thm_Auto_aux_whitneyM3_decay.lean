-- Prove2me | Theorems.hex_cc.hex_94.Thm_Auto_aux_whitneyM3_decay
-- name    : Auto.aux_whitneyM3_decay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:41.862389+00:00
-- url     : https://prove2.me/theorems/cc9429a4-f523-5a04-89fc-466307005de3
-- title:
--   Auto: aux whitney M3 decay
-- statement:
--   The Auto construction uses the aux whitney M3 decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4793-L4963
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4793-L4963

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

theorem Auto.aux_whitneyM3_decay
    (a : ℤ → ℝ) (ha : SpacedSequence a)
    (phi0 phi1 psi : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (Psi : WhitneyKernelData)
    (hpsiDecay : ∀ x : ℝ,
      |psi x| ≤ (2 : ℝ) ^ 9 * C_phiJProperties * bracketBump x ^ 2)
    (j : ℤ) (v : RealPlane) :
    |aux_planeRescale (a j) Psi.kernel v -
        (2 * tensorSquare (fun x =>
            aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
              aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v -
          tensorSquare (aux_windowRescale psi (a j)) v)| ≤
      (2 : ℝ) ^ 19 * (C_uniPair ^ 2 + C_phiJProperties ^ 2) *
        ∑ u : Fin 2,
          scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).1) *
            scaledBracketBumpReal (3 / 2 : ℝ) (a j) ((W u v).2) := by sorry
