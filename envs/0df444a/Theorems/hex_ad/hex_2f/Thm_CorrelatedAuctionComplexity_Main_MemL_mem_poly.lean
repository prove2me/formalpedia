-- Prove2me | Theorems.hex_ad.hex_2f.Thm_CorrelatedAuctionComplexity_Main_MemL_mem_poly
-- name    : CorrelatedAuctionComplexity.Main.MemL.mem_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:49.36305+00:00
-- url     : https://prove2.me/theorems/ad2f3f6f-3114-5595-9592-62341a6955de
-- title:
--   The cube map and answer map for DFPA membership are polynomial-time
-- statement:
--   Fix a rational accuracy $\varepsilon$. For DFPA instances $s$, the dimension $D(s)$ (in unary), the grid size $M_\varepsilon(s)$ (in binary), the cube map $T_s=f\circ\rho$ (Nash's map of the clone game after normalising a cube point to a legal profile) and the answer map $z\mapsto\mathrm{enc}(\rho(z))$ are all computable in polynomial time.
--
--   These are the computability hypotheses of the Sperner path-following engine, which places the approximate equilibrium problem in PPAD.
--
--   **Formalization Note** The list-level objects are those of the definition `CorrelatedAuctionComplexity_Main_MemL`; a DFPA instance is read from the packed natural-number list `nsOf s` of its binary encoding $s$.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1, Section 4.7, proof of Lemma 16 (Nash's map is polynomially computable)

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main.MemL
open Turing.MultiTapeTM

theorem mem_poly (ε : ℚ) :
    ComputableInPolyTime dimOf encBits encUnary ∧
    ComputableInPolyTime (MOf ε) encBits encNat ∧
    ComputableInPolyTime (fun p : List Bool × List ℚ => cubeMap ε p.1 p.2)
      (encPair encBits (encList Encoding.encRat)) (encList Encoding.encRat) ∧
    ComputableInPolyTime (fun p : List Bool × List ℚ => ansOf ε p.1 p.2)
      (encPair encBits (encList Encoding.encRat)) encBits := by sorry

end CorrelatedAuctionComplexity.Main.MemL
