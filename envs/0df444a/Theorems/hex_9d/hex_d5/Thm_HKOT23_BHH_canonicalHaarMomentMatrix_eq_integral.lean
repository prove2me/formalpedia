-- Prove2me | Theorems.hex_9d.hex_d5.Thm_HKOT23_BHH_canonicalHaarMomentMatrix_eq_integral
-- name    : HKOT23.BHH.canonicalHaarMomentMatrix_eq_integral
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:52.367151+00:00
-- url     : https://prove2.me/theorems/9dd5439d-5dac-59e0-b532-9ddf50a57a07
-- title:
--   The canonical Haar moment matrix is the integral of the moment matrices
-- statement:
--   For $d,k\in\mathbb N$, put $r=k+1$, let $H_d$ be the canonical normalized Haar law on $U(d)$, and let $M_{d,k}(U)$ be the paired-coordinate matrix of $U^{\otimes r}\otimes\overline U^{\otimes r}$. Then the canonical Haar moment matrix is
--   $$\operatorname{canonicalHaarMomentMatrix}(d,k)=\int_{U(d)}M_{d,k}(U)\,dH_d(U).$$
--   Both sides are matrices on the paired moment index set $\mathcal M_{d,k}$ of cardinality $d^{2(k+1)}$.
--
--   This converts the definition obtained by taking coordinates of an averaged continuous linear operator into the actual matrix-valued Bochner integral, using continuity of the coordinate map.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23PhysicalMomentPlacement.lean, lines 99–112 (source module Solutions.HKOT23PhysicalMomentPlacement). Supporting local-coordinate and Haar-averaging infrastructure for the actual BHH16 moment Hamiltonian (28)–(29), https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_6c.hex_4c.Def_HKOT23Verified_HKOT23PhysicalMomentPlacement
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.canonicalHaarMomentMatrix_eq_integral (d k : ℕ) :
    HKOT23.BHH.canonicalHaarMomentMatrix d k=
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,HKOT23.tpeMomentMatrix (k := k) U.val
        ∂QAlgorithms.Schur.unitaryHaar d := by sorry
