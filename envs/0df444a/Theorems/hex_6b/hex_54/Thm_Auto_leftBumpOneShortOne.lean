-- Prove2me | Theorems.hex_6b.hex_54.Thm_Auto_leftBumpOneShortOne
-- name    : Auto.leftBumpOneShortOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:10:14.297748+00:00
-- url     : https://prove2.me/theorems/6b544448-a6ba-5243-8c3c-ebeea39caf95
-- title:
--   Auto: left Bump One Short One
-- statement:
--   **Lemma.**
--
--   Let $\gamma=\frac12$. For every $k\le-1$ and every strictly increasing sequence of integers
--   $(k_j)_{j\in[J)}$,
--
--   $$
--   \sum_{j\in[J)}2^{-(1+\gamma)k}\int_1^2
--   \|A_{2^{k_j}t}(\varphi_{4,k})\|_2^2\,\tfrac{dt}{t}
--   \le C_{\text{lem:leftbump1\_short1}}J^{\alpha(n)},
--   $$
--
--   where
--
--   $$
--   C_{\text{lem:leftbump1\_short1}}
--   =2^2C_{\text{induct positive terms - reduction variant, Whitney}}
--   C_{\text{lem:theta\_prim},2}^2C_{\text{lem:thetat\_offcenter}}.
--   $$
--
--   See also `Auto.leftBumpOneShortOne`,
--   `Auto.inductPositiveTermsReductionWhitney`,
--   `Auto.thetaPrimitive`,
--   `Auto.thetaTOffcenter`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6939-L7022
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6939-L7022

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

theorem Auto.leftBumpOneShortOne {n : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n)
    (k : ℤ) (hk : k ≤ -1) (J : ℕ) (hJ : 0 < J)
    (ell : aux_dyadicChain J) :
    ∑ j : Fin J,
      ENNReal.ofReal (Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2)) *
        ∫⁻ t in Set.Icc (1 : ℝ) 2,
          ENNReal.ofReal t⁻¹ *
            eLpNorm
              (twistedAverageAtScale ((2 : ℝ) ^ (ell.1 j.castSucc) * t)
                (windowBasedBumpFunctions.phiFour b k) (fun i x ↦ f.1 i x))
              2 volume ^ 2 ≤
      ENNReal.ofReal (C_leftBumpOneShortOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by sorry
