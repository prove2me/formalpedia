-- Prove2me | Theorems.hex_ab.hex_c9.Thm_APSCounting893_Main_sampled_resultant_grid_evaluation
-- name    : APSCounting893.Main.sampled_resultant_grid_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:34:20.878382+00:00
-- url     : https://prove2.me/theorems/abc9c158-f324-56ef-8a0b-820de2c14898
-- title:
--   Actual sampled resultant values on a succinct four-variable grid
-- statement:
--   Fix an ordinary polynomial-time natural-number function $K$ on binary words. There is one total positive rational-node oracle $G$, with uniform exponential representation heights, and one ordinary polynomial-time node-address machine $S$ such that
--   $$\operatorname{Bits}(G)\in C_{487915}P.$$
--   For every reduced rational circuit $I$, integer sample tuple $\theta$, and $a\ge0$, write $x=\operatorname{encodeSample}(I,\theta)$. At the four-variable grid point $v_i=(a+1)^{K(x)^i}$, the designated node evaluates the actual sampled resultant:
--   $$v_G(S(\operatorname{frame}(x)\operatorname{bits}(a)))=R_{I,\theta}(v_0,v_1,v_2,v_3).$$
--
--   The construction uses the actual encoded circuit and samples, the certified degrees and homogeneous equations, and the original-coefficient resultant evaluator. Compatible prefix systems, homotopy roots, intermediate factors and the specialized input coefficient table are all constructed internally.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Equations (4.1), (4.4), (5.2)–(5.3), printed pp. 16, 20–21, and Theorem 6.4 proof, printed pp. 25–26. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Actual resultant computation follows Andrews–Garg–Schost, arXiv:2602.17904, Section 5 and Corollary 5.13, printed p. 41 (PDF p. 43). https://arxiv.org/pdf/2602.17904.

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.sampled_resultant_grid_evaluation (K : Word → ℕ)
    (hK : ComputableTidilyInPolyTime K encBits encNat) :
    ∃ (G : Word → ℕ) (c d : ℕ) (node : Word → Word),
      AtCHLevel 487915 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime node encBits encBits ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I) (a : ℕ),
        rationalNodeValue G (node (frame (encodeSample I theta)++a.bits))=
          MvPolynomial.eval (fun i : Fin 4=>((a+1 : ℕ) : ℚ)^((K (encodeSample I theta))^i.val))
            (rationalSampledResultant I theta) := by sorry
