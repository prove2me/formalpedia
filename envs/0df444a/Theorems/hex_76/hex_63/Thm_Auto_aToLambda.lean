-- Prove2me | Theorems.hex_76.hex_63.Thm_Auto_aToLambda
-- name    : Auto.aToLambda
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:32:06.293441+00:00
-- url     : https://prove2.me/theorems/7663b910-4869-5996-b0a7-6aaad30798f3
-- title:
--   Auto: a To Lambda
-- statement:
--   **Lemma ($A$ to $\Lambda_1$).**
--
--   Let $\phi\in \mathcal{S}(\mathbb{R})$.
--   Let $\mathbf{f}=(f_0,\dots,f_{n-1})$ be functions in $\mathcal{S}(\mathbb{R}^n)$.
--   Then
--
--   $$
--   \|A(\phi, {\mathbf f})\|_2^2 = \Lambda_1(\phi^{\otimes 2})(\mathbf{F}),
--   $$
--
--   where for every $i\in[n)$ and $x\in\mathbb{R}^n$,
--
--   $$
--   F_i(x)=f_i(-x_{[1,i+1)},\Sigma(x),-x_{[i+1,n)}).
--   $$
--
--   Moreover, $F_i\in\mathcal S(\mathbb{R}^n)$ and
--
--   $$
--   \|F_i\|_p=\|f_i\|_p
--   $$
--
--   for every $p\in[1,\infty]$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L742-L757
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L742-L757

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open aux_aToLambda

theorem Auto.aToLambda {n : ℕ} (hn : 1 ≤ n) (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
    ∃ F : Fin n → SchwartzMap (RealVector n) ℝ,
      (∀ i, ∀ p : ℝ≥0∞, eLpNorm (F i) p volume = eLpNorm (f i) p volume) ∧
      eLpNorm (twistedAverage phi (fun i x ↦ f i x)) 2 volume ^ 2 =
        ENNReal.ofReal
          (prismForm n 1 (by omega) hn
            (fun y ↦ phi (y.1 0) * phi (y.2 0))
            (fun i x ↦ F i x)) := by sorry
