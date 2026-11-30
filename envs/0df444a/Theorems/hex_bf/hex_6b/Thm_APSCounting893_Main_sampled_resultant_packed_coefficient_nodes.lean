-- Prove2me | Theorems.hex_bf.hex_6b.Thm_APSCounting893_Main_sampled_resultant_packed_coefficient_nodes
-- name    : APSCounting893.Main.sampled_resultant_packed_coefficient_nodes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:38:42.705542+00:00
-- url     : https://prove2.me/theorems/bf6b6852-673e-5956-95db-aea5d7fde64d
-- title:
--   Actual four-variable sampled resultant coefficient nodes
-- statement:
--   There exist one total positive rational-node oracle $G$ and one ordinary polynomial-time node-address function $S$ such that
--   $$\operatorname{Bits}(G)\in C_{497866}P,$$
--   with uniform exponential representation heights. For every reduced rational circuit $I$ and integer sample tuple $\theta$, put $x=\operatorname{encodeSample}(I,\theta)$ and
--   $$B=2^{32(|x|+1)^2}+1.$$
--   For every integer $t\ge0$, decode four exponents $e_i=\lfloor t/B^i\rfloor\bmod B$. Then the designated node is the actual sampled resultant coefficient:
--   $$v_G(S(\operatorname{frame}(x)\operatorname{bits}(t)))=[\epsilon^{e_0}w^{e_1}t^{e_2}T^{e_3}]R_{I,\theta}.$$
--
--   Here the integer used for packing the exponent vector is independent of the auxiliary variable denoted $t$ in the displayed polynomial. The identity holds for every packed integer, with higher radix digits ignored. The actual resultant, original circuit coefficients, specialized forms and all intermediate homotopy data are computed internally from the circuit and samples.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 6.4 and its proof, printed pp. 25–26: actual sampled resultant coefficient access with four auxiliary variables, together with degree bound (6.3), printed p. 24. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Kronecker substitution and univariate interpolation extract coefficients from the proved actual resultant grid evaluations.

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.sampled_resultant_packed_coefficient_nodes :
    ∃ (G : Word → ℕ) (c d : ℕ) (node : Word → Word),
      AtCHLevel 497866 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime node encBits encBits ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I) (t : ℕ),
        let x:=encodeSample I theta
        let B:=2^polyBound 32 2 x.length+1
        rationalNodeValue G (node (frame x++t.bits))=
          (rationalSampledResultant I theta).coeff
            (Finsupp.equivFunOnFinite.symm (fun i : Fin 4=>t/B^i.val%B)) := by sorry
