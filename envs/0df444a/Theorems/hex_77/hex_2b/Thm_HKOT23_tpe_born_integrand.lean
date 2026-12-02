-- Prove2me | Theorems.hex_77.hex_2b.Thm_HKOT23_tpe_born_integrand
-- name    : HKOT23.tpe_born_integrand
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:20:09.462471+00:00
-- url     : https://prove2.me/theorems/772b7e2e-5187-52c8-859a-a744aa516054
-- title:
--   Exact tensor contraction for a Born-weighted column monomial
-- statement:
--   Let $d,k\in\mathbb N$, let $V\in\mathbb C^{d\times d}$, let $u\in\mathbb C^d$, and let $a,b$ be length-$k$ row and column lists. On paired moment coordinates $((x,y),(\alpha,\beta))$, let $Y$ have value $u_x\overline{u_y}$ when $(\alpha,\beta)=(a,b)$ and zero otherwise. Let $X$ be the sum of coordinate vectors at $((j,j),(j^k,j^k))$ over all $j$, where $j^k$ is the constant word. Let $M_k(V)$ be the reordered matrix of $V^{\otimes(k+1)}\otimes\overline V^{\otimes(k+1)}$. Then
--   $$\langle Y,M_k(V)X\rangle=\sum_j|(V^*u)_j|^2\prod_{q=0}^{k-1}V_{a_qj}\overline{V_{b_qj}}.$$
--
--   No unitarity or normalization is assumed. This is the exact integrand identity behind the Born-moment tensor contraction.
-- source:
--   Local Lean source: `Solutions/HKOT23TPEContraction.lean`, lines 56–91 (module `Solutions.HKOT23TPEContraction`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23

set_option backward.isDefEq.respectTransparency false in

theorem HKOT23.tpe_born_integrand {d k : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (u : EuclideanSpace ℂ (Fin d)) (rows cols : Fin k → Fin d) :
    inner ℂ (tpeBornTest u rows cols)
      ((Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ))
        (tpeMomentMatrix (k := k) V) (tpeColumnInput d k)) =
      ∑ j, (Complex.normSq (V.conjTranspose.mulVec u.ofLp j) : ℂ)*
        columnMonomial V j rows cols := by sorry
