-- Prove2me | Theorems.hex_9a.hex_d8.Thm_Auto_lMultiplierAtScale_memDoubleSequence
-- name    : Auto.lMultiplierAtScale_memDoubleSequence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:49:39.370353+00:00
-- url     : https://prove2.me/theorems/9ad87589-3226-5380-a74e-ce8870a22846
-- title:
--   Auto: l Multiplier At Scale mem Double Sequence
-- statement:
--   **Lemma.**
--
--   Let $\gamma=(k,u,a)\in \Gamma$ and $t>0$. Then $L_{\gamma,t} \in \mathcal{X}_k$ and for $i\in [k)$,
--   $j\in \mathbb{Z}$, we have
--
--   $$
--   \lim_{t\to 0_+} (L_{\gamma,t})_{i,j} = (H_{\gamma})_{i,j} \quad\text{in}\;L^1.
--   $$
--
--   See also `Auto.lMultiplierAtScale_tendsto_hMultiplier`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L332-L345
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L332-L345

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.lMultiplierAtScale_memDoubleSequence {n : ℕ} (γ : GeometricParameters n)
    {t : ℝ} (ht : 0 < t) :
    MemDoubleSequence γ.k (lMultiplierAtScale γ t) := by sorry
