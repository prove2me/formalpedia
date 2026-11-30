-- Prove2me | Theorems.hex_54.hex_4c.Thm_Auto_gaussDominationCase1
-- name    : Auto.gaussDominationCase1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:34:01.437126+00:00
-- url     : https://prove2.me/theorems/544c9687-8314-5422-9c0a-3800cc9af911
-- title:
--   Auto: gauss Domination Case1
-- statement:
--   **Proposition (Gaussian domination, near case).**
--
--   The conclusion of Proposition `Auto.gaussianDominationCombined` holds in the case $\iota=(h,0)$,
--   $h>0$, with the constant in (`Gaussian domination main estimate`) equal to
--
--   $$
--   C_{\text{Gaussian domination, near case}}
--   =2^8\pi e^{2\pi}
--   \tilde C_{\text{standard bump},0,2}
--   C_{\text{mean value four scale Gaussian kernel estimate},2}
--   C_{\text{Kernel estimate for Gaussian domination}}
--   \max\bigl(
--   C_{\text{two bump estimate},\tfrac32,\tfrac32}+4,
--   4C_{\text{bump triangle},-\tfrac12,\tfrac12,\tfrac32,\tfrac32}
--   C_{\text{two bump estimate},\tfrac32,\tfrac32}
--   \bigr).
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7835-L7931
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7835-L7931

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.gaussDominationCase1 {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (i : Fin γ.k)
    (ι : MultiplierIndex γ) (hpositive : 0 < ι.1.1) (_hvertical : ι.1.2 = 0) :
    aux_GaussianDominationConclusion γ hkn i ι (C_gaussDominationCase1) := by sorry
