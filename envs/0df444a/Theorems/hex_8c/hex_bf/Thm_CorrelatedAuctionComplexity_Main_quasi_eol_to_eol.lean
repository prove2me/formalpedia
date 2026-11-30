-- Prove2me | Theorems.hex_8c.hex_bf.Thm_CorrelatedAuctionComplexity_Main_quasi_eol_to_eol
-- name    : CorrelatedAuctionComplexity.Main.quasi_eol_to_eol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:53:01.916878+00:00
-- url     : https://prove2.me/theorems/8cbf4a50-9f1f-5aa2-b991-2918bdd484fa
-- title:
--   End-of-Line (ConstrSOSP circuits) reduces to End-of-Line (mission encoding)
-- statement:
--   Let $\mathrm{EOL}'$ be the End-of-Line problem of Hansen and Nie (two $\wedge,\vee,\neg$ circuits $S,P$ on $n\ge1$ bits with $P(0^n)=0^n\ne S(0^n)$; answers are $x$ with $P(S(x))\ne x$, or $S(P(x))\neq x$ and $x\neq 0^n$), and let $\mathrm{EOL}$ be the mission's End-of-Line problem (circuits with $\wedge,\neg$ gates in the mission's binary record, additionally requiring $P(S(0^n))=0^n$; answers are non-zero endpoints).
--
--   Then there is a polynomial-time search reduction
--   $$\mathrm{EOL}'\le_p \mathrm{EOL}.$$
--
--   Together with the converse reduction this shows that the two End-of-Line formulations define the same class PPAD; it is used to place the auction problems, reduced to $\mathrm{EOL}'$ by Sperner path following, inside the mission's PPAD.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1 (STOC 2027 #324), Section 3 (PPAD via End-of-Line); standard Daskalakis–Goldberg–Papadimitriou End-of-Line

import Definitions.hex_87.hex_85.Def_CorrelatedAuctionComplexity_Main_PPAD
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine

set_option autoImplicit false

theorem CorrelatedAuctionComplexity.Main.quasi_eol_to_eol :
    CardinalMatching.SearchReduces QuasiStrictNE.EndOfLine
      CorrelatedAuctionComplexity.Main.EndOfLine := by sorry
