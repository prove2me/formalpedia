-- Prove2me | Theorems.hex_bf.hex_3c.Thm_Auto_formPos
-- name    : Auto.formPos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:43:42.151886+00:00
-- url     : https://prove2.me/theorems/bf3c9157-7999-51e3-b385-5dcd9c493c51
-- title:
--   Auto: form Pos
-- statement:
--   **Lemma.**
--
--   (i) Let $\Psi\in W_0(\mathbb{R}^2)$ be real-valued and assume that
--
--   $$
--   \int_{\mathbb{R}^2}g(u_0)g(u_1)\Psi(u)\,du\ge0
--   $$
--
--   for every bounded measurable $g:\mathbb{R}\to\mathbb{R}$. Then, for every $\mathbf{F}\in\mathfrak
--   F$,
--
--   $$
--   \Lambda_1(\Psi)(\mathbf{F})\ge0.
--   $$
--
--   (ii) In particular, for every real-valued $\psi\in W_0(\mathbb{R})$ and every
--   $\mathbf{F}\in\mathfrak F$,
--
--   $$
--   \Lambda_1(\psi^{\otimes2})(\mathbf{F})\ge0.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1020-L1119
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1020-L1119

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.formPos {n : ℕ} (hn : 1 ≤ n) (Psi : MKernel 1) (hPsi : MemW0 Psi)
    (hquad : ∀ g : ℝ → ℝ,
      Auto.aux_bounded g →
      0 ≤ ∫ u : RealVector 1 × RealVector 1, g (u.1 0) * g (u.2 0) * Psi u)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    0 ≤ prismForm n 1 (by omega) hn Psi (fun i x ↦ F i x) := by sorry
