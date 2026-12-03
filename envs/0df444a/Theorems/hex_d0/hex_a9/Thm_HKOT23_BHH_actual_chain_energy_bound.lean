-- Prove2me | Theorems.hex_d0.hex_a9.Thm_HKOT23_BHH_actual_chain_energy_bound
-- name    : HKOT23.BHH.actual_chain_energy_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:08:01.733936+00:00
-- url     : https://prove2.me/theorems/d0a993d2-3e94-5405-bfbb-9dd85f89a02c
-- title:
--   A conditional martingale energy bound for the actual moment Hamiltonian
-- statement:
--   Let $b\ge2$, $k\in\mathbb N$, $\ell\ge1$, and $\varepsilon,\gamma\ge0$ satisfy $\varepsilon\sqrt{2\ell}\le1$. On the original full-chain moment space, let $P_e$ be the actual placed Haar moment projections, let $G_n$ project onto the common fixed space of edges below $n$, and set $D_i=G_i-G_{i+1}$. For $i<b-1$, put $T_i=\{e<b-1:e<i+1\}$ if $i<2\ell$, and $T_i=\{e<b-1:e\le i<e+\ell\}$ otherwise; let $Q_i$ be their common fixed-space projection and $H_{T_i}$ the actual restricted Hamiltonian as a continuous operator. Suppose $x$ is annihilated by the actual full Hamiltonian ground projector, and assume
--   $$\|Q_iD_ix\|\le\varepsilon\|D_ix\|\quad(2\ell\le i<b-1),\qquad\gamma\|(I-Q_i)x\|^2\le\operatorname{Re}\langle x,H_{T_i}x\rangle\quad(i<b-1).$$
--   For the actual full moment Hamiltonian $H_{b,k}$, viewed as a continuous operator,
--   $$\frac\gamma{2\ell}(1-\varepsilon\sqrt{2\ell})^2\|x\|^2\le\operatorname{Re}\langle x,H_{b,k}x\rangle.$$
--
--   This discharges structural and boundary premises. Late ambient mixing and local gap comparisons remain assumptions; the theorem asserts neither an unconditional positive gap nor Appendix C.1.
-- source:
--   Local proved source: [Solutions/HKOT23ActualChainEnergy.lean, theorem at line 55](/home/krivi/internship/lean/Solutions/HKOT23ActualChainEnergy.lean:55) (source module Solutions.HKOT23ActualChainEnergy). Local bridge from the conditional ambient energy criterion to the actual BHH source Hamiltonian; late ambient mixing and local gap comparisons remain assumptions in actual_chain_energy_bound. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b0.hex_9d.Def_HKOT23Verified_HKOT23AmbientChainWindows
import Definitions.hex_76.hex_48.Def_HKOT23Verified_HKOT23AmbientMomentHamiltonian
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_94.Thm_HKOT23_BHH_ambientPrefixGround_full
import Theorems.hex_fa.hex_c1.Thm_HKOT23_BHH_ambient_chain_energy_bound
import Theorems.hex_e9.hex_a7.Thm_HKOT23_BHH_placedHaarMoment_commute
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.actual_chain_energy_bound {b : ℕ} (hb : 2 ≤ b) (k ell : ℕ) (hell : 0 < ell)
    (eps gamma : ℝ) (heps : 0 ≤ eps) (hgamma : 0 ≤ gamma)
    (hsmall : eps*Real.sqrt (2*ell:ℕ) ≤ 1)
    (x : EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k))
    (hx : (Matrix.toEuclideanCLM (𝕜 := ℂ)) (HKOT23.BHH.localGroundProjection hb k) x=0)
    (hmix : ∀ i : Fin (b-1),2*ell ≤ i.val →
      ‖HKOT23.BHH.ambientWindowGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k) ell i
        (HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k)) i x)‖ ≤
      eps*‖HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k)) i x‖)
    (hlocal : ∀ i : Fin (b-1),
      gamma*‖(1-HKOT23.BHH.ambientWindowGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k) ell i) x‖^2 ≤
        (inner ℂ x ((Matrix.toEuclideanCLM (𝕜 := ℂ))
          (HKOT23.BHH.restrictedMomentHamiltonian hb k (HKOT23.BHH.martingaleEdgeSet (b-1) ell i)) x)).re) :
    gamma/(2*ell:ℕ)*(1-eps*Real.sqrt (2*ell:ℕ))^2*‖x‖^2 ≤
      (inner ℂ x ((Matrix.toEuclideanCLM (𝕜 := ℂ)) (HKOT23.BHH.localMomentHamiltonian hb k) x)).re := by sorry
