-- Prove2me | Theorems.hex_64.hex_f2.Thm_APSCounting893_Main_interpolation_weights_with_retained_oracle
-- name    : APSCounting893.Main.interpolation_weights_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T22:00:01.708949+00:00
-- url     : https://prove2.me/theorems/64f2c64c-6b7d-541f-a1ac-65966235a67a
-- title:
--   Uniform interpolation weights retaining an ambient oracle
-- statement:
--   Let $F$ be a natural-valued oracle whose full output bit language is in $C_jP$, with an exponential-polynomial bound on output bit lengths. There is one natural-valued dictionary $G$, with full bit language in $C_{j+1069}P$, positive rational-node denominators and a common exponential-polynomial bit-length bound, that retains $F$ and represents every integer-grid interpolation weight.
--
--   More precisely, for every word $x$ and coefficient query $w$,
--   $$G(11x)=F(x),\qquad
--   \operatorname{value}_G(w)=[T^k]\mathcal L_{M,a}(T),$$
--   where $x_w=\operatorname{unframe}(w)$, $M=\operatorname{ofBits}(\operatorname{unframe}(x_w))+1$, $a=\operatorname{ofBits}(\operatorname{dropFrame}(x_w))\bmod M$, and $k=\operatorname{ofBits}(\operatorname{dropFrame}(w))$. Here $\mathcal L_{M,a}$ is the Lagrange basis polynomial at node $a+1$ for the grid $1,\ldots,M$. A rational node is represented by its natural magnitude, sign-bit and positive-denominator slots, as specified in the formal statement.
--
--   This supplies the source's interpolation coefficients and previously available input data in a single oracle dictionary, for use by subsequent uniform arithmetic stages.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 3.2, printed pp. 18–19 (PDF pp. 20–21), and Lemma 3.3, printed p. 20 (PDF p. 22), https://arxiv.org/pdf/2602.17904. The retained branch explicitly implements relative access to previously computed data in the interpolation construction. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.LinearAlgebra.Lagrange
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.interpolation_weights_with_retained_oracle (F : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+1069) (NaturalBitLanguage G) ∧
      (∀ x,(G x).bits.length ≤ 2^polyBound C E x.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (true::true::x)=F x) ∧
      ∀ w,
        let x:=unframe w
        let M:=ofBits (unframe x)+1
        let a:=ofBits (dropFrame x)%M
        rationalNodeValue G w=
          (Lagrange.basis Finset.univ (fun i : Fin M=>(i.val : ℚ)+1)
            ⟨a,Nat.mod_lt _ (by omega)⟩).coeff (ofBits (dropFrame w)) := by sorry
