-- Prove2me | Theorems.hex_d0.hex_ff.Thm_Auto_aux_main_twisted_theorem
-- name    : Auto.aux_main_twisted_theorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:38:05.745729+00:00
-- url     : https://prove2.me/theorems/d0ffcef9-5aa8-5da7-8388-512bde2a86cd
-- title:
--   Auto: aux main twisted theorem
-- statement:
--   **Theorem (Main twisted theorem).**
--
--   Let $n\ge 2$ be an integer. For every positive integer $J$, positive real numbers
--   $t_0<t_1<\cdots<t_J$, and every $n$-tuple of real-valued Schwartz functions ${\mathbf
--   f}=(f_i)_{i\in[n)}$ satisfying
--
--   $$
--   \|f_i\|_{2^{i+\min(n-i,2)}}=1
--   $$
--
--   for $i\in[n)$, we have
--
--   $$
--   \sum_{j\in[J)}\|A_{t_{j+1}}(\mathbf 1_{[0,1]},\mathbf f)-A_{t_j}(\mathbf 1_{[0,1]},\mathbf
--   f)\|_{L^2(\mathbb{R}^n)}^2
--   \le C_{\text{main twisted theorem}}J^{1-2^{-n+2}},
--   $$
--
--   where
--
--   $$
--   C_{\text{main twisted theorem}}=2^{666}.
--   $$
--
--   For the displayed named constants, see `Auto.aux_main_twisted_theorem`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L155-L172
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L155-L172

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_main_twisted_theorem {n : ℕ} (hn : 2 ≤ n) :
    ∀ (J : ℕ), 0 < J → ∀ (t : Fin (J + 1) → ℝ),
      StrictMono t → (∀ j, 0 < t j) →
      ∀ f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ,
        (∀ i, eLpNorm (f i) ((2 : ℝ≥0∞) ^ (i.val + min (n - i.val) 2)) volume = 1) →
        ∑ j : Fin J, eLpNorm
            (fun x ↦ aux_rte_twistedAverageAtScale (t j.succ)
                ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ))
                (fun i x ↦ f i x) x -
              aux_rte_twistedAverageAtScale (t j.castSucc)
                ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ))
                (fun i x ↦ f i x) x)
            2 volume ^ 2 ≤
          ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal
            ((J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℝ) + 2))) := by sorry
