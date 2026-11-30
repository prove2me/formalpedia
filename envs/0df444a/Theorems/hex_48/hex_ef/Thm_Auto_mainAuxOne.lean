-- Prove2me | Theorems.hex_48.hex_ef.Thm_Auto_mainAuxOne
-- name    : Auto.mainAuxOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:27:29.604297+00:00
-- url     : https://prove2.me/theorems/48ef219b-64a3-5eb2-97a9-96b5e118560a
-- title:
--   Auto: main Aux One
-- statement:
--   **Lemma.**
--
--   Suppose that $\psi:\mathbb{R}\to\mathbb{R}$ is a Schwartz function with
--
--   $$
--   {\rm supp}(\widehat\psi)\subset\mathrm{Ann}_1(1,2^2),
--   $$
--
--   and
--
--   $$
--   |\widehat\psi^{(m)}(\xi)|\le1,
--   \qquad
--   m\in[3),
--   \quad
--   \xi\in\mathbb{R}.
--   $$
--
--   Then for every $t\in[1,2]$, $J\ge1$, and every strictly increasing sequence of integers
--   $(k_j)_{j\in[J)}$,
--
--   $$
--   \sum_{j\in[J)}\|A_{2^{k_j}t}(\psi)\|_2^2
--   \le C_{\text{lem:main\_aux1}}J^{\alpha(n)},
--   $$
--
--   where
--
--   $$
--   C_{\text{lem:main\_aux1}}
--   =2^4C_{\text{induct positive terms - reduction variant, Whitney, product-type}}.
--   $$
--
--   See also `Auto.mainAuxOne`,
--   `Auto.inductPositiveTermsReductionWhitneyProduct`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L567-L648
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L567-L648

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

theorem Auto.mainAuxOne {n : ℕ} (hn : 2 ≤ n) (psi : SchwartzMap ℝ ℝ)
    (hpsi : aux_mainAuxiliaryHypotheses psi)
    (f : ReductionNormalizedTuple n) (t : ℝ) (ht : t ∈ Set.Icc 1 2)
    (J : ℕ) (hJ : 0 < J) (k : aux_dyadicChain J) :
    ∑ j : Fin J,
      eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc) * t) (fun x ↦ psi x)
        (fun i x ↦ f.1 i x)) 2 volume ^ 2 ≤
      ENNReal.ofReal (C_mainAuxOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by sorry
