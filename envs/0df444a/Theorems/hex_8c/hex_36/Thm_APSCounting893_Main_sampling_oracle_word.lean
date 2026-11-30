-- Prove2me | Theorems.hex_8c.hex_36.Thm_APSCounting893_Main_sampling_oracle_word
-- name    : APSCounting893.Main.sampling_oracle_word
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:46:37.991895+00:00
-- url     : https://prove2.me/theorems/8c36ca53-7be9-5344-b910-7825f09c9057
-- title:
--   Uniform polynomial-time construction of sampled resultant queries
-- statement:
--   There is one total uniform polynomial-time function $f$ on binary words with the following behavior. For every reduced rational arithmetic circuit $I$, let $L$ be its encoded length and $k=40(L+1)^2$. Given the framed pair of the circuit code and any random word $w$, the function outputs the prescribed encoding of the circuit together with the integer sample tuple
--   $$
--   \theta_i=1+\operatorname{bin}\bigl(w[ik:(i+1)k]\bigr),\qquad 0\le i<3n+1.
--   $$
--   Here $\operatorname{bin}$ reads the available block in little-endian binary; missing high bits are zero. The function is total on arbitrary binary inputs and requires no validity oracle. On fixed-length words containing all blocks, these coordinates give the independent uniform power-of-two grid used in Section 6.2. This verifies the query-construction step of the randomized APS algorithm.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 6.2 (power-of-two sampling grid) and proof of Theorem 1.3, printed pp. 25–27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.sampling_oracle_word :
    ∃ f : Word → Word,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime f
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (I : ReducedCircuit) (w : Word),
        f (pairWord I.C.encode w)=encodeSample I
          (fun i => ((Turing.MultiTapeTM.ofBits
            ((w.drop (i.val*polyBound 40 2 I.C.encode.length)).take
              (polyBound 40 2 I.C.encode.length))+1 : ℕ) : ℤ)) := by sorry
