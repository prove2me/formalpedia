-- Prove2me | Theorems.hex_a2.hex_70.Thm_Auto_gaussDominationCase2
-- name    : Auto.gaussDominationCase2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:25:35.094142+00:00
-- url     : https://prove2.me/theorems/a2709dda-c802-5e41-8348-834cc02b3a61
-- title:
--   Auto: gauss Domination Case2
-- statement:
--   **Proposition (Gaussian domination, far case).**
--
--   The conclusion of Proposition `Auto.gaussianDominationCombined` holds in the case $\iota=(h,0)$,
--   $h<0$, with the constant in (`Gaussian domination main estimate`) equal to
--
--   $$
--   C_{\text{Gaussian domination, far case}}
--   =3\cdot2^7e^{2\pi}
--   \tilde C_{\text{standard bump},0,3}
--   C_{\text{four scale Gaussian kernel estimate},3}
--   C_{\text{Kernel derivative estimate for Gaussian domination}}
--   C_{\text{bump triangle},1,1,2,2}
--   C_{\text{two bump estimate},2,2}.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11973-L11978
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11973-L11978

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
open Filter Topology Metric

theorem Auto.gaussDominationCase2 {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (i : Fin γ.k) (ι : MultiplierIndex γ)
    (hnegative : ι.1.1 < 0) (_hvertical : ι.1.2 = 0) :
    aux_GaussianDominationConclusion γ hkn i ι C_gaussDominationCase2 := by sorry
