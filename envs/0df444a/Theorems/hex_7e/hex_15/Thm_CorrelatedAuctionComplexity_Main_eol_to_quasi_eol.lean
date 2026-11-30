-- Prove2me | Theorems.hex_7e.hex_15.Thm_CorrelatedAuctionComplexity_Main_eol_to_quasi_eol
-- name    : CorrelatedAuctionComplexity.Main.eol_to_quasi_eol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:53:01.961696+00:00
-- url     : https://prove2.me/theorems/7e15c8a0-74a7-5d22-b07b-cb8cf238da0d
-- title:
--   End-of-Line (mission encoding) reduces to End-of-Line (ConstrSOSP circuits)
-- statement:
--   Let $\mathrm{EOL}$ be the mission's End-of-Line search problem: an instance is a binary record of two Boolean circuits $P,S:\{0,1\}^n\to\{0,1\}^n$ ($n\ge 1$, gates $\wedge,\neg$) with $P(0^n)=0^n$, $S(0^n)\neq 0^n$ and $P(S(0^n))=0^n$; an answer is a string $v\in\{0,1\}^n\setminus\{0^n\}$ with $P(S(v))\neq v$ or $S(P(v))\neq v$. Let $\mathrm{EOL}'$ be the End-of-Line problem of Hansen and Nie, whose instances are pairs of $\wedge,\vee,\neg$ circuits written with the self-delimiting `encCircuit` code.
--
--   Then there is a polynomial-time search reduction
--   $$\mathrm{EOL}\le_p \mathrm{EOL}' ,$$
--   that is, polynomial-time maps $f$ (instances) and $g$ (answers) on Cook's one-tape Turing machines such that $f$ sends every valid instance to a valid instance and $g(s,t)$ is an answer of $s$ for every answer $t$ of $f(s)$.
--
--   This connects the mission's definition of PPAD (via its own End-of-Line encoding) with the End-of-Line problem used by earlier platform reductions, so that their hardness and totality results can be reused.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1 (STOC 2027 #324), Section 3 (PPAD via End-of-Line); standard Daskalakis–Goldberg–Papadimitriou End-of-Line

import Definitions.hex_87.hex_85.Def_CorrelatedAuctionComplexity_Main_PPAD
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine

set_option autoImplicit false

theorem CorrelatedAuctionComplexity.Main.eol_to_quasi_eol :
    CardinalMatching.SearchReduces CorrelatedAuctionComplexity.Main.EndOfLine
      QuasiStrictNE.EndOfLine := by sorry
